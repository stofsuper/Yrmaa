import asyncio
import random
import re
import time
import json
import os
import traceback
import datetime
from highrise import BaseBot, Position
from highrise.models import SessionMetadata, User, CurrencyItem, Item
from emotes import EMOTE_DICT


# ── PERSISTENCE ──────────────────────────────────────────────────────
# Pin all data files to the script's own directory so they survive
# working-directory changes (e.g. process manager restarts on Replit).
_BASE_DIR       = os.path.dirname(os.path.abspath(__file__))
DATA_FILE       = os.path.join(_BASE_DIR, "chikha_data.json")
CRASH_LOG_FILE  = os.path.join(_BASE_DIR, "crash_log.json")

def load_data() -> dict:
    if os.path.exists(DATA_FILE):
        try:
            with open(DATA_FILE, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception as e:
            print(f"[Persistence] Could not load {DATA_FILE}: {e}")
    return {}

def save_data(data: dict):
    try:
        tmp = DATA_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2, ensure_ascii=False)
        os.replace(tmp, DATA_FILE)
    except Exception as e:
        print(f"[Persistence] Could not save {DATA_FILE}: {e}")


PAID_EMOTES_FILE = os.path.join(_BASE_DIR, "paid_emotes.json")

def log_crash(location: str, error: Exception, extra: str = ""):
    """Append crash info to crash_log.json for debugging."""
    try:
        entry = {
            "time":     datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            "location": location,
            "error":    str(error),
            "type":     type(error).__name__,
            "trace":    traceback.format_exc(),
            "extra":    extra,
        }
        existing = []
        if os.path.exists(CRASH_LOG_FILE):
            try:
                with open(CRASH_LOG_FILE, "r") as f:
                    existing = json.load(f)
            except Exception:
                existing = []
        existing.append(entry)
        # Keep last 200 entries only
        existing = existing[-200:]
        with open(CRASH_LOG_FILE, "w") as f:
            json.dump(existing, f, indent=2)
    except Exception as le:
        print(f"[CrashLog] Failed to write crash log: {le}")

def load_paid_emotes_file() -> set:
    if os.path.exists(PAID_EMOTES_FILE):
        try:
            with open(PAID_EMOTES_FILE, "r", encoding="utf-8") as f:
                return set(json.load(f))
        except Exception:
            pass
    return set()

def save_paid_emotes_file(emotes: set):
    try:
        # Create file if it doesn't exist
        if not os.path.exists(PAID_EMOTES_FILE):
            with open(PAID_EMOTES_FILE, "w", encoding="utf-8") as f:
                json.dump([], f)
            print(f"[PaidEmotes] Created new {PAID_EMOTES_FILE}")
        with open(PAID_EMOTES_FILE, "w", encoding="utf-8") as f:
            json.dump(sorted(emotes), f, indent=2, ensure_ascii=False)
        print(f"[PaidEmotes] Saved {len(emotes)} paid emote IDs to {PAID_EMOTES_FILE}")
    except Exception as e:
        print(f"[PaidEmotes] Could not save: {e}")


class MyBot(BaseBot):
    def __init__(self):
        super().__init__()

        # ── Early defaults (guard against partial init on exception) ──
        self.user_ratings    = {}
        self.user_total_time = {}
        self.dini_spots      = {}
        self._persist_lock   = None  # replaced by async debounce
        self._last_save      = 0.0   # debounce: save at most once per 90s
        self._tasks: set     = set() # task manager for clean shutdown
        self._active_tip_tasks: set = set()  # prevent stacked tip retries
        self.user_loop_emotes = {}  # user_id -> (emote_id, duration)
        self._loop_notinroom_count = {}  # user_id -> consecutive "not in room" errors
        self._floor_beat_errors = {}    # user_id -> timestamp of last beat emote error

        self.is_connected = False
        self._room_cache: list = []
        self._room_cache_time: float = 0.0
        self._chat_queue: asyncio.Queue = asyncio.Queue(maxsize=300)
        # Whisper queue — rate-limits send_whisper to prevent 120-player burst
        # from disconnecting the bot (same pattern as _chat_queue).
        # Capacity: 500 slots (one per pending whisper reply).
        self._whisper_queue: asyncio.Queue = asyncio.Queue(maxsize=500)
        self.owner_username = "Highrisemaroc"
        self.second_owner_username = "st0f"

        self.moderators = set()

        self.following_user = None
        self.following_username = None
        self._follow_task = None

        self.custom_greetings = {}
        self.awaiting_greeting = []
        self.looping_users = {}      # user_id -> bool
        self._loop_tasks = {}         # user_id -> asyncio.Task
        self.user_cooldowns = {}
        self.cooldown_seconds = 2
        self.passive_cooldowns = {}
        self.passive_cooldown_seconds = 90
        self._emote_react_times = {}   # user_id → last fire-react timestamp (throttle)
        self.join_points_given = set()

        # Safe defaults for persistence fields loaded later
        self.bot_last_position = None
        self.run_point1 = None
        self.run_point2 = None

        # Beat loop cycle length — kept in sync with dance_beat_loop so
        # auto_dance_on_floor can calculate the correct wait-until-next-beat.
        self.dance_beat_cycle = 12.0

        self.vip_floor = None
        self.dance_floor = None
        self.users_dancing_on_floor = {}
        self.vip_warned = set()
        self.dance_floor_emote = None
        self.dance_beat_start = 0.0

        self.floor_setup = {
            'vip':   {'step': 0, 'point1': None},
            'dance': {'step': 0, 'point1': None},
        }

        self.vip_permanent = set()
        self.vip_timed = {}
        self.contest_eligible = set()  # users who tipped 30g+ to join contest
        self.tip_totals = {}

        self.auto_tip_enabled = {}
        self.auto_tip_amount = {}
        self.auto_tip_interval = {}
        self.auto_tip_tasks = {}

        # ── 10g TIP BONUS COOLDOWNS (username → last_bonus_time) ─────
        self.tip_bonus_cooldowns = {}   # 1 hour between bonuses

        self.user_join_times = {}
        # ── Daily Quest Tracking ──────────────────────────────────────
        self.quest_day_unique_visitors = set()
        self.quest_day_start = 0.0
        self.quest_day_playtime = 0.0
        self.quest_week_unique_visitors = set()
        self.quest_week_start = 0.0
        self.quest_week_playtime = 0.0

        # ── TAP GAME ────────────────────────────────────────────────
        self.tap_game_active = False
        self.tap_game_spots = []
        self.tap_game_current = 0
        self.tap_game_radius = 1.5
        self.tap_game_points = 2
        self.tap_game_task = None

        # ── DAWYA WORD GAME ──────────────────────────────────────────
        self.dawya_active = False
        self.dawya_claimed = False
        self.dawya_current_word = None

        # ── AUTO GAME LOCK — only one auto game at a time ────────────
        self.auto_game_active = False   # True while any auto game is running

        # ── BOT EMOTE (owner-selected single looping emote) ──────────
        self.bot_emote_id = "dance-floss"  # default startup emote — owner can override with !botemote
        self.bot_emote_task = None         # asyncio.Task for the bot's own loop

        # ── FINISH THE WORD GAME ─────────────────────────────────
        self.word_active  = False
        self.word_answer  = None
        self.word_claimed = False
        
        # Word puzzles - missing letters
        self.word_puzzles = [
            ("LOV_", "LOVE"), ("HAP_Y", "HAPPY"), ("FRI_ND", "FRIEND"),
            ("FAM_LY", "FAMILY"), ("HOM_", "HOME"), ("DRE_M", "DREAM"),
            ("SMI_E", "SMILE"), ("HEA_T", "HEART"), ("PEA_E", "PEACE"),
            ("HOP_", "HOPE"), ("TRU_T", "TRUST"), ("TRU_H", "TRUTH"),
            ("FAI_H", "FAITH"), ("STR_NG", "STRONG"), ("BRA_E", "BRAVE"),
            ("KI_D", "KIND"), ("CAR_", "CARE"), ("LIF_", "LIFE"),
            ("TIM_", "TIME"), ("STA_", "STAR"), ("MOO_", "MOON"),
            ("SU_", "SUN"), ("FIR_", "FIRE"), ("WAT_R", "WATER"),
            ("EAR_H", "EARTH"), ("WIN_", "WIND"), ("RAI_", "RAIN"),
            ("SNO_", "SNOW"), ("FLOW_R", "FLOWER"), ("TRE_", "TREE"),
            ("GRAS_", "GRASS"), ("MUS_C", "MUSIC"), ("SON_", "SONG"),
            ("DAN_E", "DANCE"), ("BEA_T", "BEAT"), ("PAR_Y", "PARTY"),
            ("FU_", "FUN"), ("JO_", "JOY"), ("LAU_H", "LAUGH"),
            ("PLA_", "PLAY"), ("GAM_", "GAME"), ("WIN", "WIN"),
            ("LOS_", "LOSE"), ("FIG_T", "FIGHT"), ("POW_R", "POWER"),
            ("FOR_E", "FORCE"), ("MAG_C", "MAGIC"), ("LUC_", "LUCK"),
            ("WIS_", "WISH"), ("GIF_", "GIFT"), ("KI_G", "KING"),
            ("QUE_N", "QUEEN"), ("HER_", "HERO"), ("PRIN_E", "PRINCE"),
            ("CRO_N", "CROWN"), ("CAS_LE", "CASTLE"), ("DRA_ON", "DRAGON"),
            ("FAI_Y", "FAIRY"), ("ANG_L", "ANGEL"), ("DEV_L", "DEVIL"),
            ("GHOS_", "GHOST"), ("ZOM_IE", "ZOMBIE"), ("WIZ_RD", "WIZARD"),
            ("WIT_H", "WITCH"), ("MON_TER", "MONSTER"), ("BEA_T", "BEAST"),
            ("LIO_", "LION"), ("TIG_R", "TIGER"), ("BEA_", "BEAR"),
            ("WOL_", "WOLF"), ("CA_", "CAT"), ("DO_", "DOG"),
            ("BIR_", "BIRD"), ("FIS_", "FISH"), ("SHAR_", "SHARK"),
            ("WHAL_", "WHALE"), ("DOLP_IN", "DOLPHIN"), ("SPI_ER", "SPIDER"),
            ("SNA_E", "SNAKE"), ("ELEP_ANT", "ELEPHANT"), ("GIRA_FE", "GIRAFFE"),
            ("MON_EY", "MONKEY"), ("PAND_", "PANDA"), ("KOA_A", "KOALA"),
            ("PIZZ_", "PIZZA"), ("BURG_R", "BURGER"), ("CHOC_LATE", "CHOCOLATE"),
            ("CAND_", "CANDY"), ("COO_IE", "COOKIE"), ("CA_E", "CAKE"),
            ("COFFE_", "COFFEE"), ("MIL_", "MILK"), ("JUI_E", "JUICE"),
            ("BRE_D", "BREAD"), ("CHE_SE", "CHEESE"), ("EG_", "EGG"),
            ("APPL_", "APPLE"), ("BAN_NA", "BANANA"), ("ORAN_E", "ORANGE"),
            ("GRAP_", "GRAPE"), ("CHER_Y", "CHERRY"), ("MAN_O", "MANGO"),
            ("PEA_H", "PEACH"), ("RE_", "RED"), ("BLU_", "BLUE"),
            ("GREE_", "GREEN"), ("YELL_W", "YELLOW"), ("PURP_E", "PURPLE"),
            ("PIN_", "PINK"), ("BLAC_", "BLACK"), ("WHIT_", "WHITE"),
            ("BROW_", "BROWN"), ("GRA_", "GRAY"), ("GOL_", "GOLD"),
            ("SILV_R", "SILVER"), ("THRE_", "THREE"), ("FOU_", "FOUR"),
            ("FIV_", "FIVE"), ("SI_", "SIX"), ("SEVE_", "SEVEN"),
            ("EIGH_", "EIGHT"), ("NIN_", "NINE"), ("TE_", "TEN"),
            ("MOND_Y", "MONDAY"), ("TUESD_Y", "TUESDAY"), ("THURSD_Y", "THURSDAY"),
            ("FRID_Y", "FRIDAY"), ("SATURD_Y", "SATURDAY"), ("SUND_Y", "SUNDAY"),
            # ── 300 NEW WORDS ────────────────────────────────────────
            # Nature & Weather
            ("CLOU_", "CLOUD"), ("STOR_", "STORM"), ("THUND_R", "THUNDER"),
            ("LIGHTN_NG", "LIGHTNING"), ("RAINB_W", "RAINBOW"), ("SUNRI_E", "SUNRISE"),
            ("SUNS_T", "SUNSET"), ("TWILI_HT", "TWILIGHT"), ("DAWNM", "DAWN"),
            ("MIST_", "MISTY"), ("FOG_Y", "FOGGY"), ("BREE_E", "BREEZE"),
            ("HURRIC_NE", "HURRICANE"), ("TORNAD_", "TORNADO"), ("VOLCAN_", "VOLCANO"),
            ("EARTHQUA_E", "EARTHQUAKE"), ("TSUNAM_", "TSUNAMI"), ("GLACIE_", "GLACIER"),
            ("DESERTM", "DESERT"), ("JUNG_E", "JUNGLE"), ("FORE_T", "FOREST"),
            ("MEADOW_", "MEADOW"), ("VALL_Y", "VALLEY"), ("MOUNTA_N", "MOUNTAIN"),
            ("OCEA_", "OCEAN"), ("RIVE_", "RIVER"), ("LAK_", "LAKE"),
            ("WATERFAL_", "WATERFALL"), ("ISLAN_", "ISLAND"), ("BEAC_", "BEACH"),
            ("CLIFF_", "CLIFF"), ("CAV_", "CAVE"), ("SWAM_", "SWAMP"),
            # Animals
            ("GORRIL_A", "GORILLA"), ("CHEETHA_", "CHEETAH"), ("LEOPAR_", "LEOPARD"),
            ("JAGUA_", "JAGUAR"), ("PANTHRE", "PANTHER"), ("BUFFA_O", "BUFFALO"),
            ("RHINOCER_S", "RHINOCEROS"), ("HIPPOPO_AMUS", "HIPPOPOTAMUS"),
            ("CROCODI_E", "CROCODILE"), ("ALLIGATO_", "ALLIGATOR"),
            ("PENGU_N", "PENGUIN"), ("FLAMIN_O", "FLAMINGO"), ("PEACOC_", "PEACOCK"),
            ("PARRO_", "PARROT"), ("EAGL_", "EAGLE"), ("FALCO_", "FALCON"),
            ("OWL_", "OWL"), ("RABB_T", "RABBIT"), ("SQUIRR_L", "SQUIRREL"),
            ("HEDGEH_G", "HEDGEHOG"), ("FOXM", "FOX"), ("DEE_", "DEER"),
            ("MOOSE_", "MOOSE"), ("ZEBR_", "ZEBRA"), ("CAMEL_", "CAMEL"),
            ("LLAM_", "LLAMA"), ("ALPAC_", "ALPACA"), ("KANGARO_", "KANGAROO"),
            ("WOMBAT_", "WOMBAT"), ("PLATYPUS_", "PLATYPUS"), ("HAMST_R", "HAMSTER"),
            ("GUINEAP_G", "GUINEAPIG"), ("TURTL_", "TURTLE"), ("TORTO_SE", "TORTOISE"),
            ("LIZARD_", "LIZARD"), ("CHAMELEON_", "CHAMELEON"), ("GECKOM", "GECKO"),
            ("OCTOP_S", "OCTOPUS"), ("JELLYFI_H", "JELLYFISH"), ("LOBST_R", "LOBSTER"),
            ("CRAB_", "CRAB"), ("SHRIM_", "SHRIMP"), ("SALM_N", "SALMON"),
            ("TUNAF", "TUNA"), ("SWORDFIS_", "SWORDFISH"), ("CLOWNFIS_", "CLOWNFISH"),
            ("STARFIS_", "STARFISH"), ("SEAHORS_", "SEAHORSE"), ("MANTARA_", "MANTA"),
            # Food & Drinks
            ("SUSH_", "SUSHI"), ("RAMEN_", "RAMEN"), ("NOODL_", "NOODLE"),
            ("PASTAT", "PASTA"), ("LASAGN_", "LASAGNA"), ("BURRIT_", "BURRITO"),
            ("TACOS_", "TACOS"), ("NACHOS_", "NACHOS"), ("GRILL_D", "GRILLED"),
            ("SANDWIC_", "SANDWICH"), ("HOTDO_", "HOTDOG"), ("WAFFL_", "WAFFLE"),
            ("PANCAK_", "PANCAKE"), ("DONUT_", "DONUT"), ("MUFFI_", "MUFFIN"),
            ("BROWNI_", "BROWNIE"), ("CUPCAK_", "CUPCAKE"), ("MACARON_", "MACARON"),
            ("ICECREA_", "ICECREAM"), ("YOGURT_", "YOGURT"), ("BUTTER_", "BUTTER"),
            ("HONEF", "HONEY"), ("SYRUP_", "SYRUP"), ("JAMF", "JAM"),
            ("PICKL_", "PICKLE"), ("MUSTARD_", "MUSTARD"), ("KETCHUP_", "KETCHUP"),
            ("MAYONNAI_E", "MAYONNAISE"), ("VINEGAR_", "VINEGAR"), ("OLIV_", "OLIVE"),
            ("AVOCAD_", "AVOCADO"), ("BROCCOL_", "BROCCOLI"), ("SPINACH_", "SPINACH"),
            ("CARROT_", "CARROT"), ("CUCUMB_R", "CUCUMBER"), ("TOMA_O", "TOMATO"),
            ("ONION_", "ONION"), ("GARL_C", "GARLIC"), ("GING_R", "GINGER"),
            ("POTAT_", "POTATO"), ("CORN_", "CORN"), ("MUSHROOM_", "MUSHROOM"),
            ("LEMON_", "LEMON"), ("LIME_", "LIME"), ("STRAWBERR_", "STRAWBERRY"),
            ("BLUEBER_Y", "BLUEBERRY"), ("RASPBER_Y", "RASPBERRY"), ("WATERMEL_N", "WATERMELON"),
            ("PINEAPPL_", "PINEAPPLE"), ("COCONUT_", "COCONUT"), ("PAPAY_", "PAPAYA"),
            ("GUAV_", "GUAVA"), ("KIWI_", "KIWI"), ("POMEGRANA_E", "POMEGRANATE"),
            ("LYCHEE_", "LYCHEE"), ("ALMOND_", "ALMOND"), ("CASHEW_", "CASHEW"),
            ("WALNUT_", "WALNUT"), ("PISTACHIO_", "PISTACHIO"), ("HAZELN_T", "HAZELNUT"),
            ("SMOOTHI_", "SMOOTHIE"), ("LEMONAD_", "LEMONADE"), ("MILKSHA_E", "MILKSHAKE"),
            ("ESPRESSO_", "ESPRESSO"), ("CAPPUCIN_", "CAPPUCCINO"), ("LATTE_", "LATTE"),
            ("MATCHA_", "MATCHA"), ("BUBBLETEN_", "BUBBLETEA"),
            # Sports & Activities
            ("FOOTBAL_", "FOOTBALL"), ("BASKETBAL_", "BASKETBALL"), ("BASEBAL_", "BASEBALL"),
            ("TENNI_", "TENNIS"), ("BADMINTO_", "BADMINTON"), ("VOLLEYBAL_", "VOLLEYBALL"),
            ("SWIMMIN_", "SWIMMING"), ("RUNNIN_", "RUNNING"), ("CYCLIN_", "CYCLING"),
            ("SKATIN_", "SKATING"), ("SKATEBOAR_", "SKATEBOARD"), ("SURFINF", "SURFING"),
            ("SNOWBOAR_", "SNOWBOARD"), ("SKIINF", "SKIING"), ("ROCKCLI_B", "ROCKCLIMB"),
            ("BOXIN_", "BOXING"), ("WRESTLIN_", "WRESTLING"), ("JUDOF", "JUDO"),
            ("KARAT_", "KARATE"), ("TAEKWOND_", "TAEKWONDO"), ("YOGAF", "YOGA"),
            ("GYMNASTIC_", "GYMNASTICS"), ("ARCHERYM", "ARCHERY"), ("FENCIN_", "FENCING"),
            ("GOLFM", "GOLF"), ("CRICKE_", "CRICKET"), ("RUGBYM", "RUGBY"),
            ("HOCKE_", "HOCKEY"), ("LACROSS_", "LACROSSE"), ("POLON", "POLO"),
            # Technology
            ("PHON_", "PHONE"), ("LAPTO_", "LAPTOP"), ("TABLET_", "TABLET"),
            ("COMPUTE_", "COMPUTER"), ("KEYBOAR_", "KEYBOARD"), ("MOUS_", "MOUSE"),
            ("MONITO_", "MONITOR"), ("PRINTE_", "PRINTER"), ("SCANNE_", "SCANNER"),
            ("ROUTER_", "ROUTER"), ("MODEM_", "MODEM"), ("BLUETOOT_", "BLUETOOTH"),
            ("WIRELES_", "WIRELESS"), ("INTERNE_", "INTERNET"), ("WEBSIT_", "WEBSITE"),
            ("APPLICATI_N", "APPLICATION"), ("SOFTWAR_", "SOFTWARE"), ("HARDWAR_", "HARDWARE"),
            ("DATABAS_", "DATABASE"), ("PASSWOR_", "PASSWORD"), ("HACKE_", "HACKER"),
            ("ROBOTM", "ROBOT"), ("DRONEF", "DRONE"), ("SATELLIT_", "SATELLITE"),
            ("ROCKE_", "ROCKET"), ("SPACESHI_", "SPACESHIP"), ("ASTRONAU_", "ASTRONAUT"),
            # Emotions & Personality
            ("ANGR_", "ANGRY"), ("SCAR_D", "SCARED"), ("EXCIT_D", "EXCITED"),
            ("BOREDO_", "BOREDOM"), ("NERVOU_", "NERVOUS"), ("CONFIDEN_", "CONFIDENT"),
            ("JEALOU_", "JEALOUS"), ("SURPRIS_D", "SURPRISED"), ("DISGUSTE_", "DISGUSTED"),
            ("ASHAME_", "ASHAMED"), ("PROUDE", "PROUD"), ("GRATEFU_", "GRATEFUL"),
            ("GENEROU_", "GENEROUS"), ("PATIEN_", "PATIENT"), ("CREATIV_", "CREATIVE"),
            ("AMBITIOU_", "AMBITIOUS"), ("DETERMINEF", "DETERMINED"), ("LOYALF", "LOYAL"),
            ("HONESTR", "HONEST"), ("COURAGEOU_", "COURAGEOUS"), ("HUMOROU_", "HUMOROUS"),
            ("INTELLIGEN_", "INTELLIGENT"), ("WISDOMF", "WISDOM"), ("CURIOU_", "CURIOUS"),
            # Places & Travel
            ("AIRPOR_", "AIRPORT"), ("STATIO_", "STATION"), ("HOSPITA_", "HOSPITAL"),
            ("SCHOO_", "SCHOOL"), ("UNIVERSIT_", "UNIVERSITY"), ("LIBRAR_", "LIBRARY"),
            ("MUSEU_", "MUSEUM"), ("THEATR_", "THEATRE"), ("CINEM_", "CINEMA"),
            ("RESTAURAN_", "RESTAURANT"), ("HOTE_", "HOTEL"), ("CASINOG", "CASINO"),
            ("STADIU_", "STADIUM"), ("GYMF", "GYM"), ("PARKM", "PARK"),
            ("GARDE_", "GARDEN"), ("PLAYGROUN_", "PLAYGROUND"), ("ZOOF", "ZOO"),
            ("AQUARIU_", "AQUARIUM"), ("AMUSEMEN_", "AMUSEMENT"), ("MARKETF", "MARKET"),
            ("MALLM", "MALL"), ("SUPERMARKE_", "SUPERMARKET"), ("PHARMACYF", "PHARMACY"),
            ("BAKERYF", "BAKERY"), ("BUTCHERF", "BUTCHER"), ("BARBERSHOP_", "BARBERSHOP"),
            # Clothes & Fashion
            ("SHIR_", "SHIRT"), ("TROUSER_", "TROUSERS"), ("JACKET_", "JACKET"),
            ("SWEAT_R", "SWEATER"), ("HOODIE_", "HOODIE"), ("COAT_", "COAT"),
            ("DRESS_", "DRESS"), ("SKIRT_", "SKIRT"), ("BLOUSE_", "BLOUSE"),
            ("JEANS_", "JEANS"), ("SHORTS_", "SHORTS"), ("LEGGING_", "LEGGINGS"),
            ("SNEAKER_", "SNEAKERS"), ("BOOT_", "BOOTS"), ("SANDAL_", "SANDALS"),
            ("HEEL_", "HEELS"), ("SLIPPER_", "SLIPPERS"), ("SCARFF", "SCARF"),
            ("GLOVE_", "GLOVES"), ("HAT_", "HAT"), ("CAP_", "CAP"),
            ("SUNGLASSE_", "SUNGLASSES"), ("NECKLAC_", "NECKLACE"), ("BRACELE_", "BRACELET"),
            ("EARRING_", "EARRINGS"), ("RING_", "RING"), ("WATCH_", "WATCH"),
            # Music & Art
            ("GUITA_", "GUITAR"), ("PIAN_", "PIANO"), ("VIOLIN_", "VIOLIN"),
            ("DRUM_", "DRUMS"), ("FLUT_", "FLUTE"), ("TRUMPE_", "TRUMPET"),
            ("SAXOPHON_", "SAXOPHONE"), ("HARP_", "HARP"), ("ACCORDIO_", "ACCORDION"),
            ("UKULEL_", "UKULELE"), ("MICROPHON_", "MICROPHONE"), ("SPEAKE_", "SPEAKER"),
            ("HEADPHON_", "HEADPHONES"), ("PAINTBRUS_", "PAINTBRUSH"), ("CANVA_", "CANVAS"),
            ("SCULPTUR_", "SCULPTURE"), ("PHOTOGRAP_", "PHOTOGRAPH"), ("PORTRAI_", "PORTRAIT"),
            ("LANDSCAP_", "LANDSCAPE"), ("ABSTRACTF", "ABSTRACT"), ("ORIGAMIF", "ORIGAMI"),
            # Space & Science
            ("PLANE_", "PLANET"), ("GALAX_", "GALAXY"), ("UNIVERS_", "UNIVERSE"),
            ("ASTEROI_", "ASTEROID"), ("COMET_", "COMET"), ("NEBUL_", "NEBULA"),
            ("BLACKHOL_", "BLACKHOLE"), ("GRAVITF", "GRAVITY"), ("ORBI_", "ORBIT"),
            ("ATMOSPHER_", "ATMOSPHERE"), ("OXYGE_", "OXYGEN"), ("HYDROGE_", "HYDROGEN"),
            ("CARBO_", "CARBON"), ("MOLECUL_", "MOLECULE"), ("ATON", "ATOM"),
            ("ELECTRO_", "ELECTRON"), ("PROTON_", "PROTON"), ("NEUTRO_", "NEUTRON"),
            ("ENERG_", "ENERGY"), ("MAGNETI_M", "MAGNETISM"), ("GRAVITON_", "GRAVITON"),
        ]

        # ── NUMBER GUESS GAME ────────────────────────────────────────
        self.numguess_active  = False
        self.numguess_answer  = None
        self.numguess_guessed = set()  # usernames who already guessed this round (ONE guess per player)
        self.numguess_winners = []   # all correct guessers get 1pt

        # ── BOSS FIGHT ───────────────────────────────────────────
        self.boss_active      = False
        self.boss_hp          = 0
        self.boss_kills_count = 0  # Track total boss kills for 15-kill bonus
        self.boss_max_hp      = 250
        self.boss_task        = None
        self.boss_player_hp   = {}   # username -> current hp (starts at 100)
        self.boss_attack_cd   = {}   # username -> last attack time (cooldown)

        # ── TRAP GAME ────────────────────────────────────────────
        self.trap_active      = False
        self.trap_picks       = {}   # username -> number picked
        self.trap_bombs       = set() # the 3 bomb numbers

        self.dawya_words = [
            # Darija originals
            'dawya', 'zwina', 'mzyan', 'labas',
            'bghit', 'chkun', 'walo', 'bzaf',
            'safi', 'mrhba', '3ziza',
            # More Darija
            'khouya', 'emeer', 'sahbi', 'sahba',
            'hamdollah', 'inshallah', 'machi', 'aya',
            'stof', 'bslama', 'rynx', 'aji',
            'dawya', 'sola', 'safae', 'vexlll',
            'nta', 'nti', 'sugarly',
            'kolshi', 'Amine', 'shukran', 'afak',
            'xdevilx', 'zwine', 'achrafrajawi', 'ghzala',
            'l7al', 'jinx', 'vega',
            'derri', 'houda', 'bhal', 'fhmt',
            # English words
            'sunshine', 'rainbow', 'butterfly', 'champion',
            'welcome', 'winner', 'magic', 'lucky',
            'amazing', 'beautiful', 'fantastic', 'awesome',
            'highrise'
            , 'legend', 'star',
            'diamond', 'golden', 'happy', 'smile',
        ]



        # ── AUTO-RESPONSES ───────────────────────────────────────────
        self.auto_responses = {
            'salam': ['<#ff8c00>Salam ! 👋', '<#9b59b6>Wa3likom salam! 😊', '<#00cfff>Salam, labas 3lik? ✨', '<#ff69b4>Salam! Mrhba bik! 💙'],
            'hello': ['<#f1c40f>Salam khoya! 👋', '<#00e676>Mrhba bik! 😊', '<#bf00ff>Ahlan wa sahlan! ✨'],
            'bonjour': ['<#ff4500>Salam! 👋', '<#f1c40f>Sbah lkhir! ☀️', '<#ff69b4>Mrhba bik! 😊'],
            'labas': ['<#00e676>Labas, hamdollah! 💫', '<#9b59b6>Bikhir, wenta labas? 😊', '<#ff8c00>Kolchi bikhir! ✨', '<#00cfff>Hamdollah, labas 3lik? 💙'],
            'cv': ['<#f1c40f>Bikhir hamdollah! 😊', '<#ff69b4>Labas, wenta cv? ✨', '<#bf00ff>Kolchi mezyan! 💫'],
            'kifash': ['<#00cfff>Mezyan, hamdollah! 💫', '<#ff8c00>Bikhir, wenta labas? 😊'],
            'wach': ['<#9b59b6>Labas, kolchi mezyan! 😊', '<#f1c40f>Bikhir hamdollah! ✨'],
            'bye': ['<#ff8c00>Bslama 👋', '<#00cfff>Alla ysahel 3lik! 💙', '<#9b59b6>Sir bslama! ✨', '<#ff69b4>T3awd terja3! 💫'],
            'besslama': ['<#f1c40f>Bslama! 👋', '<#bf00ff>Alla ysahel 3lik! 💙', '<#ff4500>Sir bslama ✨'],
            'au revoir': ['<#00e676>Bslama! 👋', '<#ff8c00>Alla ysahel! 💙', '<#9b59b6>T3awd terja3! ✨'],
            'merci': ['<#ff69b4>Bla jmil khoya! 😊', '<#00cfff>Ma3lich, ra7a! 💙', '<#f1c40f>Bla jmil! ✨'],
            'shukran': ['<#bf00ff>Bla jmil! 😊', '<#ff8c00>Ma3lich khoya! 💙', '<#00e676>3la rahatk! ✨'],
            'svp': ['<#ff69b4>N3am? Ana hna! 😊', '<#9b59b6>Gol liya! 👂', '<#f1c40f>Wach bghiti? ✨'],
            'afak': ['<#00cfff>N3am khoya? 😊', '<#ff4500>Gol liya! 👂', '<#bf00ff>Ana hna bach n3awnek! ✨'],
            'bot': [],  # handled separately below with gender-aware compliments
            'mezyan': ['<#00e676>Mezyan bzaf! 😊', '<#ff69b4>Ah mezyan hamdollah! ✨', '<#bf00ff>Kolchi mezyan! 💫'],
            'mzn': ['<#ff8c00>Mezyan bzaf! 😊', '<#00cfff>Hamdollah! ✨'],
            'zwina': ['<#ff69b4>Nta zwina! 😊', '<#9b59b6>Nti zwin/a bzaf! ✨', '<#f1c40f>Kolchi zwina 3andkom! 💫'],
        }

        # ── BOT COMPLIMENTS (gender-aware, Darija + French) ─────────
        # Female compliments — triggered when username hints girl or randomly
        self.bot_compliments_female = [
            "<#ff69b4>💫 Wach ana? Ana bot dyalek, hna bach nkhdm 3lik ya queen! 👑",
            "<#ff69b4>🌸 Nti la plus belle dans had room — tbarkllah 3lik ya 7lwa! ✨",
            "<#e91e8c>💝 Ya lalla, nti zwina bzaf — même les étoiles kaygharso 3lik! 🌟",
            "<#ff4499>🌺 Nti comme le jasmin — ta présence tfarh kol wa7ed! 💐",
            "<#c2185b>👸 Ya princesse, 3andek energy positif — had room t3mra bik! ✨",
            "<#ff69b4>💖 Nti machi ghir zwina, nti kaman strong w smart — allez queen! 🔥",
            "<#e91e8c>🌷 Tbarkllah 3lik ya 7lwa, sourirtek kaykhli had room ydwi! 😊",
            "<#ff1493>✨ Nti comme une étoile filante — rare, brillante, w inoubliable! 💫",
            "<#ff69b4>💕 Ya lalla, ta beauté c'est rien comparée à ta personnalité! 👑",
            "<#c2185b>🌸 Nti la définition de la classe w l'élégance — respect! 💎",
        ]
        # Male compliments
        self.bot_compliments_male = [
            "<#00cfff>💫 Wach ana? Ana bot dyalek, hna bach nkhdm 3lik ya khouya! 🤖",
            "<#00bcd4>🔥 Nta boss had room — ta présence kaytfarq! 👑",
            "<#1565c0>⚡ Ya khouya, nta fort w respecté — had room m7taja bik! 💪",
            "<#0288d1>🌟 Nta comme un lion — calm en surface, mais powerful f da5el! 🦁",
            "<#00acc1>💎 Ya sa7bi, style dyalek 3la khi — même le bot kayct7ashm bik! 😎",
            "<#1976d2>🚀 Nta machi ghir beau, nta kaman inspirant — allez champion! 🏆",
            "<#0097a7>✨ Ta présence f had room kaytfarq — respecté w aimé ya khouya! 💫",
            "<#00cfff>💪 Nta l'exemple dyel l'homme qui sait ce qu'il veut — chapeau! 👏",
            "<#1565c0>🔥 Ya khouya, ta confiance w ton énergie — mazal ktsayb! ⚡",
            "<#0288d1>🌊 Nta cool comme l'océan — profond, calme, w irrésistible! 💙",
        ]
        # Gender-neutral compliments (fallback)
        self.bot_compliments_neutral = [
            "<#bf00ff>💫 Wach ana? Ana bot dyalek — hna f khidmatk 24/7! 🤖✨",
            "<#9b59b6>🌟 Ta présence f had room kayna 3liha — mrhba bik dima! 💜",
            "<#7b1fa2>⚡ Nta/nti l meilleur(e) — had room t3mra bik/bik! 👑",
            "<#ab47bc>💎 Chwiya d compliment mn bot: nta/nti vraiment spécial(e)! ✨",
            "<#8e24aa>🔥 Ana bot — mais même moi kayan3jebni energy dyalek! 💫",
            "<#bf00ff>✨ Tbarkllah 3lik/3lik — nta/nti sunshine dyel had room! ☀️",
            "<#9c27b0>💫 Nta/nti not just a player — nta/nti l âme dyel had room! 🌟",
            "<#7b1fa2>✨ Bot ou pas, kayan3jebni style dyalek — class w respect! 💜",
        ]

        # ── FEMALE NAME HINTS (to guess gender) ─────────────────────
        self._female_hints = [
            'a', 'ia', 'ina', 'iya', 'ara', 'ira', 'oua', 'aya', 'aya',
            'sara', 'nora', 'layla', 'salma', 'hiba', 'rima', 'dina',
            'yasmine', 'fatima', 'zineb', 'meryem', 'soukaina', 'khadija',
            'houda', 'ghita', 'nadia', 'samira', 'hafsa', 'loubna',
            'wiam', 'ikram', 'nihal', 'chaimae', 'sanaa', 'hajar',
            'imane', 'manal', 'kawtar', 'safae', 'siham', 'bouchra',
            'girl', 'lalla', 'nti', 'zwina', 'queen', 'princess',
        ]
        self._male_hints = [
            'amine', 'mehdi', 'omar', 'youssef', 'hassan', 'hamza',
            'karim', 'bilal', 'soufiane', 'ayoub', 'zakaria', 'othmane',
            'reda', 'ilyas', 'adam', 'tariq', 'khalid', 'rachid',
            'mourad', 'nabil', 'saad', 'hicham', 'achraf', 'walid',
            'boy', 'khouya', 'nta', 'zwin', 'king', 'boss',
        ]
        # Records ALL users (including mods) who say bad words
        self.bad_word_log = {}   # loaded from persistence below
        self.bad_word_warns = {}  # username -> warn count (resets after mute)

        # ── DETAILED USER STATS ───────────────────────────────────────
        # user_stats[username] = {
        #   "messages": int,       total chat messages
        #   "bad_words": int,      total bad word violations
        #   "riddle_wins": int,    riddle correct answers
        #   "word_wins": int,      dawya word challenge wins
        #   "spot_wins": int,      spot game wins
        #   "reactions": int,      reactions received from other players
        #   "visits": int,         number of room joins
        # }
        self.user_stats = {}   # loaded from persistence below

        # ── BAD WORDS FILTER (Moroccan + International) ─────────────
        self.bad_words = [
            '97ba', '9ahba', 'qahba', 'kahba',
            'zaml', 'zamal', 'zamel', 'zeml', 'z4ml', 'z4mal',
            'fuck', 'bitch', 'whore', 'slut',
            'sex', 'l7wa', '7wa', '3ahira', 'fahisha',
            'porn', 'porno', 'xxnx', 'xnxx', 'pornhub',
            'nhwik', 'n7wik', 'hawi', '7awi',
            'kol khara', 'kolkhara',
            'wld l97ba', 'wld l9ahba',
            'dick', 'pussy', 'cock', 'penis', 'vagina',
            'shit', 'asshole',
            'nayek', 'maniak',
            'sharmouta', 'sharmota', 'mtnayak', 'zbi','tarma','9lawi','mlawi','krk','fkark','zabi','zebi','zok','mtniyak',
        ]

        # ── TRUTH OR DARE (Moroccan Darija) ─────────────────────────
        self.truths = [
            "Chno hiya l7aja li bghiti tbdlha f rasek? 🤔",
            "Mn hiya l crush dyalek l'awwel f7ayatek? 💘",
            "Chno hiya l7aja li bghiti dir walakin khassek t5af? 😅",
            "Ash hiya l7aja li khssak thshm menha? 🙈",
            "Wach dar 3lik wahd chi 7aja 3jebtek bzzaf? Gol lina! 😂",
            "Chno hiya l'mousa f7ayatek daba hadi? 😬",
            "Men hiya l'insana li bagha/bagha t3ish m3aha 3omrek kollu? 💙",
            "Ash hiya l'amaniya li bagha t7a9e9ha had l'3am? 🌟",
            "Wach 3lik chi sir li ma3rfu 7ta wa7ed? Gol lina! 🤫",
            "Ash hiya l7aja li k5alik tebki bla sabab? 😢",
            "Chno hiya l'hobby li khassak tbd'a walakin 3ib 3lik? 🎭",
            "Mn hiya l'insana li bagha t3tazal menha f7ayatek? 👋",
        ]
        # ── LOAD JOKES, RIDDLES, DARES ───────────────────────────────
        def _load_json(filename, key):
            try:
                with open(filename, 'r', encoding='utf-8') as f:
                    return [item[key] for item in json.load(f)]
            except Exception as e:
                print(f"[JSON] Could not load {filename}: {e}")
                return []

        loaded_dares = _load_json("tahadi.json", "dare")
        loaded_jokes = _load_json("nokat.json",  "joke")

        # ── LOAD swalouat.json LOCALLY ───────────────────────────────
        loaded_riddles  = _load_json("swalouat.json", "riddle")
        loaded_answers  = _load_json("swalouat.json", "answer")
        try:
            with open("swalouat.json", "r", encoding="utf-8") as _f:
                _raw = json.load(_f)
            loaded_variants = [item.get("variants", []) for item in _raw]
            print(f"[JSON] Loaded {len(loaded_riddles)} riddles from swalouat.json")
        except Exception:
            loaded_variants = [[] for _ in loaded_riddles]

        # ── LOAD hajayat.json (Moroccan riddles in Arabic) ───────────
        loaded_hajayat = []
        loaded_hajayat_answers = []
        try:
            with open("hajayat.json", "r", encoding="utf-8") as _f:
                hajayat_raw = json.load(_f)
            for item in hajayat_raw:
                if "|" in item:
                    riddle, answer = item.split("|", 1)
                    loaded_hajayat.append(riddle.strip())
                    loaded_hajayat_answers.append(answer.strip())
            print(f"[JSON] Loaded {len(loaded_hajayat)} hajayat from hajayat.json")
        except Exception as e:
            print(f"[JSON] Could not load hajayat.json: {e}")
            loaded_hajayat = []
            loaded_hajayat_answers = []

        # Fall back to built-in dares if JSON missing
        self.dares = loaded_dares if loaded_dares else [
            "Kteb 'Ana bot w khdam bzaf!' f chat! 🤖",
            "Dir 3 emotes m5talefin f saf wa7ed! 💃",
            "3tik l'okhrin 3 compliments daba f chat! 💙",
            "Kteb message bdarija kollu b 7rouf kbar (CAPS)! 📢",
        ]
        self.jokes             = loaded_jokes    # 200 jokes from nokat.json
        self.riddles           = loaded_riddles  # riddles from swalouat.json
        self.riddle_answers    = loaded_answers
        self.riddle_variants   = loaded_variants  # spelling variants per riddle
        
        # Hajayat (Moroccan riddles in Arabic)
        self.hajayat = loaded_hajayat
        self.hajayat_answers = loaded_hajayat_answers

        self.room_riddle_active = False
        self.room_riddle_answer = None
        self.room_riddle_is_word_puzzle = False  # True = exact match required
        self.room_riddle_last_time = 0
        self.room_riddle_cooldown = 10
        self.room_riddle_variants = []
        
        # Hajayat state (same logic as riddles)
        self.room_hajaya_active = False
        self.room_hajaya_answer = None
        self.room_hajaya_last_time = 0
        self.room_hajaya_cooldown = 10
        
        # ── 50 RIDDLE MILESTONE BONUS ────────────────────────────────
        self.riddle_milestone_count = 0  # Total riddles answered by ALL players
        self.riddle_milestone_target = 50  # Bonus at 50 riddles
        self.riddle_milestone_bonus = 10   # 10 gold bars bonus

        # ── 100g Challenge ────────────────────────────────────────────
        self.challenge_active   = False
        self.challenge_scores   = {}    # username -> correct count
        self.challenge_target   = 5     # first to 5 wins
        self.challenge_prize    = 50    # auto-paid to winner
        self.challenge_answer   = None
        self.challenge_variants = []

        self.emote_dict = EMOTE_DICT
        self.emote_keys = list(self.emote_dict.keys())
        # Pre-built lookup maps — avoid rebuilding on every chat message
        self._emote_lower_map   = {k.lower(): k for k in self.emote_dict}
        self._emote_nospace_map = {k.lower().replace(" ", ""): k for k in self.emote_dict}

        # Pre-compiled bad word patterns — avoids recompiling on every message
        self._bad_word_patterns = [
            (w, re.compile(r"(?<![a-z0-9])" + re.escape(w) + r"(?![a-z0-9])"))
            for w in self.bad_words
        ]

        # ── PAID EMOTES LOG ──────────────────────────────────────────
        self.paid_emotes: set = {
            # Confirmed paid from scan — do NOT send these to users
            "sit-idle-cute", "sit-idle-phone-text",
            "idle-dance-swinging", "idle-laying-phone-talking", "idle-laying-phone-texting",
            "idle-phone-camera", "idle-phone-talking", "idle-crouched",
            "emote-lust", "emote-hero", "emote-headball", "emote-superpose",
            "emote-graceful", "emote-frollicking", "emote-knocking-screen",
            "emote-phone", "emote-rifle", "emote-thought",
            "emote-outfit", "emote-outfit2", "emote-pose11", "emote-pose12", "emote-pose13",
            "emote-oops",
            "emoji-flex", "emoji-cursing",
            "dance-spiritual", "dance-robotic", "dance-martial-artist", "dance-floss",
            "dance-breakdance", "dance-ballet", "dance-true-heart", "dance-mine",
            "dance-popularvibe", "dance-swagbounce", "dance-woah", "dance-freshprince",
            "dance-twerk", "dance-wait", "dance-tiktok15", "dance-tiktok16",
            "hcc-jetpack",
        }
        self._load_paid_emotes()
        saved = load_data()
        self.moderators       = set(saved.get("moderators", []))
        self.vip_permanent    = set(saved.get("vip_permanent", []))
        self.vip_timed        = saved.get("vip_timed", {})
        self.contest_eligible = set(saved.get("contest_eligible", []))
        self.tip_totals       = saved.get("tip_totals", {})
        self.user_total_time  = saved.get("user_total_time", {})
        self.user_ratings     = saved.get("user_ratings", {})
        self.custom_greetings = saved.get("custom_greetings", {})
        self.vip_floor        = saved.get("vip_floor", None)
        self.dance_floor      = saved.get("dance_floor", None)
        self.bot_last_position = saved.get("bot_last_position", None)
        self.bot_emote_id     = saved.get("bot_emote_id", "dance-floss")
        self.riddle_milestone_count = saved.get("riddle_milestone_count", 0)  # Load milestone progress
        self.boss_kills_count = saved.get("boss_kills_count", 0)  # Load boss kills for 15-kill bonus
        _saved_loops = saved.get("user_loop_emotes", {})
        self.user_loop_emotes = {uid: tuple(v) for uid, v in _saved_loops.items()}
        self.tap_game_spots   = [tuple(s) for s in saved.get("tap_game_spots", [])]
        self.dini_spots        = {str(k): v for k, v in saved.get("dini_spots", {}).items()}
        _rp1 = saved.get("run_point1", None)
        _rp2 = saved.get("run_point2", None)
        self.run_point1 = tuple(_rp1) if _rp1 else None
        self.run_point2 = tuple(_rp2) if _rp2 else None
        import datetime as _dt
        _midnight_now = _dt.datetime.now().replace(hour=0,minute=0,second=0,microsecond=0).timestamp()
        self.quest_day_start    = saved.get("quest_day_start", _midnight_now)
        self.quest_day_unique_visitors = set(saved.get("quest_day_visitors", []))
        self.quest_day_playtime = saved.get("quest_day_playtime", 0.0)
        # Reset if saved day is before today's midnight
        if self.quest_day_start < _midnight_now:
            self.quest_day_start = _midnight_now
            self.quest_day_unique_visitors = set()
            self.quest_day_playtime = 0.0

        _monday_now = (_dt.datetime.now() - _dt.timedelta(days=_dt.datetime.now().weekday())).replace(hour=0,minute=0,second=0,microsecond=0).timestamp()
        self.quest_week_start    = saved.get("quest_week_start", _monday_now)
        self.quest_week_unique_visitors = set(saved.get("quest_week_visitors", []))
        self.quest_week_playtime = saved.get("quest_week_playtime", 0.0)
        # Cap at 5000 to prevent unbounded RAM growth over months of operation
        _raw_jpg = saved.get("join_points_given", [])
        self.join_points_given   = set(_raw_jpg[-5000:]) if len(_raw_jpg) > 5000 else set(_raw_jpg)
        if self.quest_week_start < _monday_now:
            self.quest_week_start = _monday_now
            self.quest_week_unique_visitors = set()
            self.quest_week_playtime = 0.0
        self.bad_word_log      = saved.get("bad_word_log", {})
        self.user_stats        = saved.get("user_stats", {})
        print("[Persistence] Data loaded from disk")

    # ─────────────────────────────────────────────────────────────────
    #  PERSISTENCE
    # ─────────────────────────────────────────────────────────────────
    def _persist(self):
        """Debounced async save — max once every 90s, no threading."""
        now = time.time()
        if now - self._last_save < 90:
            return
        self._last_save = now
        snapshot = {
            "moderators":       list(self.moderators),
            "vip_permanent":    list(self.vip_permanent),
            "vip_timed":        dict(self.vip_timed),
            "contest_eligible": list(self.contest_eligible),
            "tip_totals":       dict(self.tip_totals),
            "user_total_time":  dict(self.user_total_time),
            "user_ratings":     dict(self.user_ratings),
            "custom_greetings": dict(self.custom_greetings),
            "vip_floor":        self.vip_floor,
            "dance_floor":      self.dance_floor,
            "bot_last_position": self.bot_last_position,
            "tap_game_spots":   [list(s) for s in self.tap_game_spots if s is not None],
            "dini_spots":        dict(self.dini_spots),
            "run_point1":        list(self.run_point1) if self.run_point1 else None,
            "run_point2":        list(self.run_point2) if self.run_point2 else None,
            "quest_day_start":    self.quest_day_start,
            "quest_day_visitors": list(self.quest_day_unique_visitors),
            "quest_day_playtime": self.quest_day_playtime,
            "quest_week_start":    self.quest_week_start,
            "quest_week_visitors": list(self.quest_week_unique_visitors),
            "quest_week_playtime": self.quest_week_playtime,
            "bad_word_log":      dict(self.bad_word_log),
            "user_stats":        dict(self.user_stats),
            "join_points_given": list(self.join_points_given),
            "bot_emote_id":     self.bot_emote_id,
            "user_loop_emotes": {uid: list(v) for uid, v in self.user_loop_emotes.items()},
            "riddle_milestone_count": self.riddle_milestone_count,
            "boss_kills_count": self.boss_kills_count,
        }
        asyncio.create_task(self._persist_async(snapshot))

    async def _persist_async(self, snapshot: dict):
        """Write snapshot to disk fully inside the event loop — no threads."""
        try:
            tmp = DATA_FILE + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(snapshot, f, indent=2, ensure_ascii=False)
            os.replace(tmp, DATA_FILE)
        except Exception as e:
            print(f"[Persist Error] {e}")

    def create_task(self, coro):
        """Create and track an asyncio task for clean shutdown."""
        task = asyncio.create_task(coro)
        self._tasks.add(task)
        task.add_done_callback(self._tasks.discard)
        return task

    async def on_stop(self):
        """Clean shutdown — cancel all tracked tasks before exit."""
        print("[STOP] Cancelling all tasks...")
        for task in list(self._tasks):
            task.cancel()
        await asyncio.sleep(1)
        print("[STOP] Done.")

    def _load_paid_emotes(self):
        # Create file if missing
        import os as _os
        if not _os.path.exists(PAID_EMOTES_FILE):
            save_paid_emotes_file(self.paid_emotes)
            print(f"[PaidEmotes] Created new {PAID_EMOTES_FILE}")
        loaded = load_paid_emotes_file()
        self.paid_emotes.update(loaded)
        print(f"[PaidEmotes] {len(self.paid_emotes)} paid emotes blocked ({len(loaded)} from file)")

    def _record_paid_emote(self, emote_id: str):
        if emote_id not in self.paid_emotes:
            self.paid_emotes.add(emote_id)
            save_paid_emotes_file(self.paid_emotes)
            print(f"[PaidEmotes] Recorded new paid emote: {emote_id}")

    async def auto_save_loop(self):
        tick = 0
        while True:
            await asyncio.sleep(60)
            try:
                if not self.is_connected:
                    continue
                tick += 1
                await self.update_all_user_times()
                self.clean_expired_vip()

                # Every 60 minutes — award 30 XP to every user currently in the room
                if tick % 60 == 0 and self.user_join_times:
                    try:
                        room_users = await self.safe_get_room_users()
                        for u, _ in room_users:
                            if u.id in self.user_join_times and u.id != self.highrise.my_id:
                                self.add_rating_points(u.username, 30)
                                print(f"[Points] +30 time points → {u.username}")
                    except Exception as e:
                        print(f"[Points] Error awarding time points: {e}")

                # Prune stale cooldown dicts to prevent memory growth
                now_prune = time.time()
                self.user_cooldowns  = {k: v for k, v in self.user_cooldowns.items()  if now_prune - v < 300}
                self.passive_cooldowns = {k: v for k, v in self.passive_cooldowns.items() if now_prune - v < 300}
                self.tip_bonus_cooldowns = {k: v for k, v in self.tip_bonus_cooldowns.items() if now_prune - v < 7200}
                self._emote_react_times  = {k: v for k, v in self._emote_react_times.items()  if now_prune - v < 120}
                # Cap join_points_given — it grows forever otherwise (1 entry per visitor)
                if len(self.join_points_given) > 5000:
                    self.join_points_given = set(list(self.join_points_given)[-5000:])
                # Prune vip_warned — only needed while user is in room
                self.vip_warned.clear()

                self._persist()
                print("[Persistence] Auto-saved")
            except asyncio.CancelledError:
                return
            except Exception as e:
                log_crash("auto_save_loop", e)
                print(f"[Persistence] Auto-save error: {e}")

    async def position_saver_loop(self):
        while True:
            await asyncio.sleep(60)  # Every 60 seconds
            try:
                if not self.is_connected:
                    continue
                if not self.following_user:
                    room_users = await self.safe_get_room_users()
                    bot_pos = next((p for u, p in room_users if u.id == self.highrise.my_id), None)
                    if bot_pos and hasattr(bot_pos, 'x'):
                        self.bot_last_position = {
                            'x': bot_pos.x,
                            'y': bot_pos.y,
                            'z': bot_pos.z,
                            'facing': getattr(bot_pos, 'facing', 'FrontRight')
                        }
                        print(f"[Position] Saved ({bot_pos.x}, {bot_pos.y}, {bot_pos.z})")
            except asyncio.CancelledError:
                return
            except Exception as e:
                print(f"[Position] Error saving position: {e}")

    # ── GOLD BAR HELPER ──────────────────────────────────────────────
    def to_gold_bar(self, amount: int) -> str | None:
        """Convert integer amount to Highrise gold bar string.
        Only exact supported values work: 1,5,10,50,100,500,1000,5000,10000"""
        mapping = {
            1: "gold_bar_1",
            5: "gold_bar_5",
            10: "gold_bar_10",
            50: "gold_bar_50",
            100: "gold_bar_100",
            500: "gold_bar_500",
            1000: "gold_bar_1k",
            5000: "gold_bar_5000",
            10000: "gold_bar_10k",
        }
        return mapping.get(amount, None)

    async def get_wallet_gold(self) -> int:
        """Return the bot's current gold balance from its wallet. Returns 0 on failure."""
        try:
            wallet = (await self.highrise.get_wallet()).content
            for item in wallet:
                if isinstance(item, CurrencyItem) and item.type == "gold":
                    return item.amount
        except Exception as e:
            print(f"[Wallet] Could not fetch wallet: {e}")
        return 0

    def is_owner(self, user: User) -> bool:
        return (user.username.lower() == self.owner_username.lower() or
                user.username.lower() == self.second_owner_username.lower())

    def is_mod(self, user: User) -> bool:
        return user.username in self.moderators

    def is_owner_or_mod(self, user: User) -> bool:
        return self.is_owner(user) or self.is_mod(user)

    # ─────────────────────────────────────────────────────────────────
    #  COLOR GRADIENTS (Per-character coloring for public chat!)
    # ─────────────────────────────────────────────────────────────────
    def gradient_text(self, text: str, gradient_type: str = "rainbow") -> str:
        """Return text with a single solid color based on type."""
        colors = {
            "rainbow": "bf00ff",
            "fire":    "ff4500",
            "ocean":   "00affe",
            "pink":    "ff69b4",
            "green":   "00e676",
            "purple":  "9b59b6",
            "sunset":  "ff8c00",
            "cyan":    "00ffff",
            "gold":    "ffd700",
        }
        color = colors.get(gradient_type, "ffffff")
        return f"<#{color}>{text}"
    
    def random_gradient(self) -> str:
        """Get random gradient type"""
        return random.choice(["rainbow", "fire", "ocean", "pink", "green", "purple", "sunset", "cyan", "gold"])
    
    # ─────────────────────────────────────────────────────────────────
    #  VIP ACCESS SYSTEM
    # ─────────────────────────────────────────────────────────────────
    def has_vip_access(self, username: str) -> bool:
        """Check if user has VIP access (mod, permanent, or active timed)"""
        # Owner and mods always have access
        if username.lower() in (self.owner_username.lower(), self.second_owner_username.lower()) or username in self.moderators:
            return True
        # Permanent VIP
        if username in self.vip_permanent:
            return True
        # Timed VIP (check if not expired)
        if username in self.vip_timed:
            if time.time() < self.vip_timed[username]:
                return True
            else:
                # Expired, remove
                del self.vip_timed[username]
                return False
        return False

    def clean_expired_vip(self):
        """Remove expired VIP access"""
        current_time = time.time()
        expired = [user for user, expiry in self.vip_timed.items() if current_time >= expiry]
        for user in expired:
            del self.vip_timed[user]
        if expired:
            print(f"[VIP] Cleaned {len(expired)} expired VIP access")

    def get_vip_status_text(self, username: str) -> str:
        """Get VIP status description"""
        if username.lower() in (self.owner_username.lower(), self.second_owner_username.lower()):
            return "👑 Owner (Permanent VIP)"
        if username in self.moderators:
            return "🛡️ Moderator (Permanent VIP)"
        if username in self.vip_permanent:
            return "💎 Permanent VIP (500g)"
        if username in self.vip_timed:
            expiry = self.vip_timed[username]
            remaining = expiry - time.time()
            if remaining > 0:
                days = int(remaining / 86400)
                hours = int((remaining % 86400) / 3600)
                if days > 0:
                    return f"⏰ VIP Access: {days}d {hours}h remaining"
                else:
                    return f"⏰ VIP Access: {hours}h remaining"
        return "❌ No VIP Access"

    # ─────────────────────────────────────────────────────────────────
    #  STARTUP
    # ─────────────────────────────────────────────────────────────────
    async def _restore_position(self, pos: dict):
        await asyncio.sleep(4)  # Let room fully load first
        try:
            x, y, z = pos['x'], pos['y'], pos['z']
            facing = pos.get('facing', 'FrontRight')
            await self.highrise.walk_to(Position(x, y, z, facing))
            print(f"[Position] Moved to ({x}, {y}, {z}, {facing})")
        except Exception as e:
            print(f"[Position] Could not restore position: {e}")

    async def safe_get_room_users(self):
        """Return the shared room cache — never hits the API directly."""
        return list(self._room_cache)

    # ─────────────────────────────────────────────────────────────────
    #  CHAT HELPERS — safe splitting + rate-limited queue
    # ─────────────────────────────────────────────────────────────────
    _MAX_CHAT_LEN = 250  # Highrise limit is 255; 5-char safety buffer

    def _split_msg(self, msg: str) -> list:
        """Split a message into ≤ _MAX_CHAT_LEN chunks.

        Tries to split on newlines first, then spaces, falling back to a
        hard cut.  Continuation chunks are prefixed/suffixed with '...'
        so the conversation looks natural in public chat.
        """
        limit = self._MAX_CHAT_LEN
        if len(msg) <= limit:
            return [msg]
        chunks = []
        remaining = msg
        while len(remaining) > limit:
            # Room for '...' suffix
            cut_zone = remaining[:limit - 3]
            # Prefer splitting at a newline
            nl = cut_zone.rfind('\n')
            sp = cut_zone.rfind(' ')
            if nl > limit // 2:
                idx    = nl
                suffix = ''
                prefix = ''
            elif sp > limit // 2:
                idx    = sp
                suffix = '...'
                prefix = '...'
            else:
                idx    = limit - 3
                suffix = '...'
                prefix = '...'
            chunks.append(remaining[:idx] + suffix)
            remaining = prefix + remaining[idx:].lstrip('\n ')
        if remaining:
            chunks.append(remaining)
        return chunks

    async def _chat_worker(self):
        """Drain the chat queue — max 1 message per second to avoid rate-limit disconnects."""
        while True:
            try:
                msg = await self._chat_queue.get()
                if not self.is_connected:
                    # Drop the message immediately — don't sleep 0.5s per message.
                    # Sleeping here means a 300-message backlog takes 150s to drain
                    # on reconnect, making the bot look dead even though it's back online.
                    self._chat_queue.task_done()
                    continue
                try:
                    # Final safety cap — _chat() already splits, but guard against
                    # any direct queue.put_nowait() calls elsewhere in the code.
                    if len(msg) > 255:
                        print(f"[Chat] Message too long ({len(msg)} chars) — truncating")
                        msg = msg[:252] + '...'
                    await self.highrise.chat(msg)
                except Exception as e:
                    err = str(e).lower()
                    if "closing transport" in err or "not connected" in err:
                        self.is_connected = False
                    elif "too long" in err or "message too long" in err:
                        print(f"[Chat] Dropped oversized message ({len(msg)} chars): {msg[:60]}")
                    else:
                        print(f"[Chat] Send error: {e}")
                finally:
                    self._chat_queue.task_done()
                await asyncio.sleep(1.1)
            except asyncio.CancelledError:
                return
            except Exception as e:
                log_crash("_chat_worker", e)
                await asyncio.sleep(1.0)

    async def _whisper_worker(self):
        """Drain the whisper queue — max 1 whisper per 0.8s.

        With 120 players all requesting !r at once, 120 send_whisper calls
        would fire instantly without this queue.  Highrise rate-limits whispers
        aggressively (approx 1-2/s); exceeding that causes a disconnect.
        This worker serialises every whisper so the socket never gets slammed.
        120 whispers at 0.8s each = 96s to fully drain — players get their
        riddles sequentially but the bot stays alive the whole time.
        """
        while True:
            try:
                user_id, text = await self._whisper_queue.get()
                if not self.is_connected:
                    self._whisper_queue.task_done()
                    continue
                try:
                    if len(text) > 255:
                        text = text[:252] + '...'
                    await self.highrise.send_whisper(user_id, text)
                except Exception as e:
                    err = str(e).lower()
                    if "closing transport" in err or "not connected" in err:
                        self.is_connected = False
                    elif "rate" in err or "429" in err:
                        # Back off and re-queue the message so it's not lost
                        await asyncio.sleep(2.0)
                        try:
                            self._whisper_queue.put_nowait((user_id, text))
                        except asyncio.QueueFull:
                            pass
                    else:
                        print(f"[Whisper] Error for {user_id}: {e}")
                finally:
                    self._whisper_queue.task_done()
                await asyncio.sleep(0.8)
            except asyncio.CancelledError:
                return
            except Exception as e:
                log_crash("_whisper_worker", e)
                await asyncio.sleep(1.0)

    def _whisper(self, user_id: str, text: str):
        """Enqueue a whisper for rate-limited delivery.

        Replaces all direct `self._whisper(...)` calls.
        Non-blocking — drops silently if the queue is full (bot under extreme load).
        """
        try:
            self._whisper_queue.put_nowait((user_id, text))
        except asyncio.QueueFull:
            print(f"[Whisper] Queue full — dropping whisper to {user_id}: {text[:40]}")

    def _chat(self, msg: str):
        """Enqueue a chat message for rate-limited sending.

        Long messages are automatically split into ≤ 250-char chunks
        (Highrise drops the connection on messages over 255 chars).
        Each chunk is queued separately and sent 1.1 s apart.
        Non-blocking.
        """
        for part in self._split_msg(msg):
            if not part.strip():
                continue
            try:
                self._chat_queue.put_nowait(part)
            except asyncio.QueueFull:
                print(f"[Chat] Queue full — dropping: {part[:60]}")

    async def _room_cache_loop(self):
        """Refresh the room user list every 10 seconds.

        NEVER sets is_connected=False — only the SDK on_disconnect does that.
        The old 3s polling + stale-cache check in keep_alive was a self-kill loop:
          poll fails → cache stale → keep_alive marks disconnected →
          all loops stop → SDK heartbeat starved → real disconnect.
        """
        _fail_count = 0
        while True:
            try:
                sleep_time = 25 if _fail_count == 0 else min(25 * (2 ** min(_fail_count, 3)), 120)
                await asyncio.sleep(sleep_time)
                if not self.is_connected:
                    _fail_count = 0
                    continue
                # FIX #5 — removed asyncio.wait_for wrapper.
                # wait_for cancels the coroutine mid-flight when timeout fires,
                # which corrupts the in-progress WebSocket frame and disconnects the bot.
                # Let the SDK manage its own timeout; catch Exception below instead.
                result = await self.highrise.get_room_users()
                if hasattr(result, "content"):
                    self._room_cache = result.content
                    self._room_cache_time = time.time()
                    _fail_count = 0
                else:
                    print(f"[Cache] Unexpected response: {result}")
                    _fail_count += 1
            except asyncio.CancelledError:
                return
            except Exception as e:
                err = str(e).lower()
                if "closing transport" in err or "not connected" in err:
                    # WebSocket is shutting down — stop polling immediately.
                    # on_disconnect will set is_connected=False and the loop
                    # guard at the top will pause until reconnect.
                    self.is_connected = False
                    _fail_count = 0
                    print(f"[Cache] Transport closing — pausing until reconnect")
                elif "rate" in err or "429" in err:
                    _fail_count += 1
                    print(f"[Cache] Rate limited (fail #{_fail_count})")
                else:
                    _fail_count += 1
                    print(f"[Cache] Error (fail #{_fail_count}): {e}")

    async def keep_position_loop(self):
        """Detect if bot got respawned and walk back to saved position."""
        await asyncio.sleep(30)
        while True:
            await asyncio.sleep(15)
            try:
                if not self.is_connected or self.following_user:
                    continue
                if not self.bot_last_position:
                    continue
                room_users = await self.safe_get_room_users()
                bot_pos = next((p for u, p in room_users if u.id == self.highrise.my_id), None)
                if bot_pos and hasattr(bot_pos, 'x'):
                    dx = abs(bot_pos.x - self.bot_last_position['x'])
                    dz = abs(bot_pos.z - self.bot_last_position['z'])
                    # If bot moved more than 5 units from saved pos — likely respawned
                    if dx > 5 or dz > 5:
                        print(f"[Position] Bot drifted ({dx:.1f}, {dz:.1f}) — walking back")
                        await self.highrise.walk_to(Position(
                            float(self.bot_last_position['x']),
                            float(self.bot_last_position['y']),
                            float(self.bot_last_position['z']),
                            str(self.bot_last_position.get('facing', 'FrontRight'))
                        ))
            except Exception as e:
                log_crash("keep_position_loop", e)
                print(f"[Position] keep_position error: {e}")
                await asyncio.sleep(15)

    async def keep_alive(self):
        """Read-only health monitor. NEVER modifies is_connected.

        Old bug: set is_connected=False when cache was stale >60s.
        With 3s polling, a handful of timeouts = stale cache = false
        disconnect → all loops stop → SDK heartbeat starved → real disconnect.
        Only the SDK's own on_disconnect event owns that flag.
        """
        while True:
            await asyncio.sleep(60)
            try:
                age = time.time() - self._room_cache_time
                if age < 30:
                    print(f"[KeepAlive] OK (cache {age:.0f}s old, connected={self.is_connected})")
                elif age < 120:
                    print(f"[KeepAlive] Cache stale {age:.0f}s — watching")
                else:
                    print(f"[KeepAlive] WARNING cache stale {age:.0f}s (connected={self.is_connected})")
            except Exception as e:
                print(f"[KeepAlive] Error: {e}")

    async def on_start(self, session_metadata: SessionMetadata):
        self.is_connected = True
        is_reconnect = hasattr(self, '_tasks_started')
        print(f"[Start] {'Reconnected' if is_reconnect else 'Bot fully loaded!'}")

        # Reset all in-progress game state — those sessions are dead
        self.auto_game_active   = False
        self.numguess_active    = False;  self.numguess_answer    = None
        self.dawya_active       = False;  self.dawya_current_word = None
        self.tap_game_active    = False
        self.challenge_active   = False;  self.challenge_answer   = None
        self.room_riddle_active = False;  self.room_riddle_answer = None
        self.room_hajaya_active = False;  self.room_hajaya_answer = None  # Reset hajaya state
        self.boss_active        = False;  self.boss_hp            = 0
        self.trap_active        = False;  self.trap_picks         = {};  self.trap_bombs = set()

        # Initialize API semaphore for this event loop
        self._api_semaphore = asyncio.Semaphore(3)

        # Restart bot emote loop if one was active before disconnect
        if self.bot_emote_id:
            if self.bot_emote_task and not self.bot_emote_task.done():
                self.bot_emote_task.cancel()
            _eid   = self.bot_emote_id
            _ename = next((k for k, v in self.emote_dict.items() if v[0] == _eid), None)
            _dur   = float(self.emote_dict[_ename][1]) if _ename else 10.0
            async def _delayed_emote_start(eid=_eid, dur=_dur):
                await asyncio.sleep(5)   # wait until fully in room before sending emote
                if self.bot_emote_id == eid:
                    if self.bot_emote_task and not self.bot_emote_task.done():
                        self.bot_emote_task.cancel()
                    self.bot_emote_task = asyncio.create_task(self.bot_emote_loop(eid, dur))
            asyncio.create_task(_delayed_emote_start())
            print(f"[Start] Scheduled bot_emote_loop for {_eid} (5s delay)")

        # Restore user emote loops for users still in room.
        # On reconnect: use a 30-second delayed restoration so the room cache
        # refreshes first — prevents "Target user not in room" spam from stale data.
        if self.user_loop_emotes:
            if is_reconnect:
                asyncio.create_task(self._delayed_loop_restore())
                print(f"[Start] Scheduled delayed loop restoration (30s) for {len(self.user_loop_emotes)} loop(s)")
            else:
                room_ids = {u.id for u, _ in self._room_cache}
                restored = 0
                for uid, (eid, dur) in list(self.user_loop_emotes.items()):
                    if uid in room_ids and uid not in self.looping_users:
                        self._start_loop(uid, self.loop_emote(uid, eid, dur))
                        restored += 1
                    else:
                        self.user_loop_emotes.pop(uid, None)
                if restored:
                    print(f"[Start] Restored {restored} user emote loop(s)")

        # Only announce on first boot
        if not is_reconnect:
            try:
                self._chat("<#ff2200> Mchit Jbt food chkon bgha tacos\U0001f957\U0001f377\U0001f355 \U0001f31f results updated/reviewed, let's play \u25b6\ufe0f")
            except Exception as e:
                print(f"[Start] Boot message failed: {e}")

        # Restore bot position
        if self.bot_last_position:
            target_pos = {
                'x': float(self.bot_last_position['x']),
                'y': round(float(self.bot_last_position['y']), 1),
                'z': float(self.bot_last_position['z']),
                'facing': str(self.bot_last_position.get('facing', 'FrontRight'))
            }
        else:
            target_pos = {'x': 11.5, 'y': 11.75, 'z': 0.5, 'facing': 'FrontRight'}

        asyncio.create_task(self._restore_position(target_pos))

        # Task registry — maps attribute name -> coroutine factory
        # On first boot: all are None so all get created.
        # On reconnect: only dead (done/cancelled) tasks get restarted.
        task_registry = [
            ('_task_chat_worker',     self._chat_worker),
            ('_task_whisper_worker',  self._whisper_worker),
            ('_task_room_cache_loop', self._room_cache_loop),
            ('_task_bot_brain',       self.bot_brain),
            ('_task_announcements',   self.periodic_announcements),
            ('_task_floor_monitor',   self.floor_monitor),
            ('_task_dance_beat',      self.dance_beat_loop),
            ('_task_auto_save',       self.auto_save_loop),
            ('_task_position_saver',  self.position_saver_loop),
            ('_task_keep_alive',      self.keep_alive),
            ('_task_game_scheduler',  self.auto_game_scheduler),
            ('_task_auto_tap',        self.auto_tap_game_loop),
            ('_task_auto_lb',         self.auto_lb_loop),
            ('_task_keep_position',   self.keep_position_loop),
        ]

        restarted = []
        for attr, factory in task_registry:
            existing = getattr(self, attr, None)
            if existing is None or existing.done():
                task = asyncio.create_task(factory())
                setattr(self, attr, task)
                restarted.append(attr)

        if not is_reconnect:
            self._tasks_started = True
            print("[Tasks] Background tasks started")
        else:
            if restarted:
                print(f"[Tasks] Reconnected — restarted {len(restarted)} dead tasks: {restarted}")
            else:
                print("[Tasks] Reconnected — all tasks still alive")

    # ─────────────────────────────────────────────────────────────────
    #  FLOOR MONITOR (Dance floor auto-dance, VIP floor restricted)
    # ─────────────────────────────────────────────────────────────────
    async def floor_monitor(self):
        await asyncio.sleep(5)
        while True:
            try:
                await asyncio.sleep(10)  # Increased from 5s to 10s - less API load
                if not self.is_connected:
                    continue
                if not self.vip_floor and not self.dance_floor:
                    continue
                room_users = await self.safe_get_room_users()
                for user, position in room_users:
                    if user.id == self.highrise.my_id:
                        continue
                    # Skip seated/anchored users — AnchorPosition has no x/y/z
                    if not hasattr(position, 'x'):
                        continue

                    # VIP floor check — warn once per entry, not every 2s
                    if self.vip_floor and self.is_on_floor(position, self.vip_floor):
                        if not self.has_vip_access(user.username):
                            if user.id not in self.vip_warned:
                                self.vip_warned.add(user.id)
                                self._chat(
                                    f"🚫 @{user.username}, VIP floor requires VIP access!\n"
                                    f"💎 30g = 1 day | 100g = 7 days | 500g = Permanent"
                                )
                    else:
                        self.vip_warned.discard(user.id)
                    
                    # Dance floor — register user so beat loop picks them up
                    if self.dance_floor and self.is_on_floor(position, self.dance_floor):
                        if user.id not in self.users_dancing_on_floor:
                            # Check beat error cooldown — don't re-add user if they
                            # just errored (e.g. sat down but cache is stale).
                            # 60s cooldown prevents repeated "Target user not in room" spam.
                            last_err = self._floor_beat_errors.get(user.id, 0)
                            if time.time() - last_err < 60:
                                pass  # Skip — still in error cooldown
                            else:
                                # Set to False (pending) BEFORE spawning task — dedup guard.
                                self.users_dancing_on_floor[user.id] = False
                                asyncio.create_task(self.auto_dance_on_floor(user.id, user.username))
                    else:
                        # User left dance floor — remove immediately
                        if user.id in self.users_dancing_on_floor:
                            del self.users_dancing_on_floor[user.id]
                            
            except Exception as e:
                log_crash("floor_monitor", e)
                print(f"Error in floor monitor: {e}")

    async def auto_dance_on_floor(self, user_id, username):
        """
        Called when a user steps onto the dance floor.
        Marks them as 'pending' (False) so the beat loop skips them until the
        next beat boundary — then flips them to True so they join in perfect sync.
        """
        try:
            # Mark as pending — beat loop only fires emotes for True entries
            self.users_dancing_on_floor[user_id] = False

            # Calculate exact wait until the next beat boundary.
            # IMPORTANT: use self.dance_beat_cycle (the actual sleep the beat loop
            # uses — max(emote_sleep, 12s)) NOT the raw emote duration.
            # Using raw duration caused desync because the beat loop's real cycle
            # is often 12s minimum regardless of how short the emote is.
            if self.dance_floor_emote and self.dance_floor_emote in self.emote_dict:
                cycle   = self.dance_beat_cycle  # actual beat loop cycle length
                elapsed = time.time() - self.dance_beat_start
                # Modulo handles the case where we're more than one cycle behind
                wait = max(0.0, cycle - (elapsed % max(cycle, 0.001)))
                if wait > 0.1:
                    await asyncio.sleep(wait)

            # FIX #1 — guard: if floor_monitor already removed this user during
            # our wait (they stepped off the floor), do NOT re-add them.
            if user_id not in self.users_dancing_on_floor:
                return
            # Activate — included in the very next beat tick
            self.users_dancing_on_floor[user_id] = True

        except Exception as e:
            log_crash("auto_dance_on_floor", e)
            print(f"Error in auto_dance_on_floor: {e}")
            # FIX #1 — same guard in the except path
            if user_id not in self.users_dancing_on_floor:
                return
            self.users_dancing_on_floor[user_id] = True

    async def _safe_react(self, reaction: str, user_id: str):
        """Rate-limited react — max 5 concurrent, 0.2s pace per slot."""
        if not hasattr(self, "_api_semaphore") or self._api_semaphore is None:
            self._api_semaphore = asyncio.Semaphore(3)
        async with self._api_semaphore:
            try:
                await self.highrise.react(reaction, user_id)
            except Exception as e:
                print(f"[React] {reaction} failed for {user_id}: {e}")
            await asyncio.sleep(0.25)

    async def _safe_teleport(self, user_id: str, position):
        """Rate-limited teleport."""
        if not hasattr(self, "_api_semaphore") or self._api_semaphore is None:
            self._api_semaphore = asyncio.Semaphore(3)
        async with self._api_semaphore:
            try:
                await self.highrise.teleport(user_id, position)
            except Exception as e:
                print(f"[Teleport] failed for {user_id}: {e}")
            await asyncio.sleep(0.25)

    def _boss_hp_bar(self) -> str:
        """Return emoji block HP bar for the boss."""
        pct = self.boss_hp / self.boss_max_hp
        filled = int(pct * 10)
        empty  = 10 - filled
        if pct > 0.6:
            block = "🟩"  # green
        elif pct > 0.3:
            block = "🟧"  # orange
        else:
            block = "🟥"  # red
        return block * filled + "🟦" * empty

    async def _run_boss_fight(self):
        """Run one Boss Fight round — room cooperates to kill the boss."""
        # Require at least 3 players in the room
        room_users = await self.safe_get_room_users()
        real_users = [u for u, _ in room_users if u.id != self.highrise.my_id]
        if len(real_users) < 3:
            self.boss_active = False
            return  # skip silently — not enough players

        self.boss_active    = True
        self.boss_hp        = self.boss_max_hp
        self.boss_player_hp = {}
        self.boss_attack_cd = {}

        # Show boss kill progress
        remaining_kills = 15 - self.boss_kills_count
        
        self._chat(
            f"<#ff0000>💀 DARK LORD appears! ⚡{self.boss_max_hp} HP⚡\n"
            f"<#00ff00>🗡️ Attack: !attack !a !at\n"
            f"<#00ff00>⚔️ Quick: ee aa qq ww rr tt yy uu dd ff gg hh jj\n"
            f"<#ff0000>⚔️ Boss HP: {self._boss_hp_bar()} {self.boss_max_hp}/{self.boss_max_hp}\n"
            f"<#ffff00>⚠️ Boss strikes back every 20s! 🏆+100 XP if you win!\n"
            f"<#ffaa00>📊 Boss kills: {self.boss_kills_count}/15 ({remaining_kills} until 5g jackpot!)"
        )

        taunt_fired = False  # taunt fires only once if nobody attacks
        game_start  = time.time()

        try:
            while self.boss_active and self.boss_hp > 0:
                await asyncio.sleep(20)
                if not self.boss_active or self.boss_hp <= 0:
                    break

                # Auto-end if nobody attacked after 60s
                if not self.boss_player_hp and time.time() - game_start > 60:
                    self._chat(f"<#ff0000>💀 DARK LORD left — nobody dared to fight! 😈")
                    break

                # Boss attacks a random active player
                room_users = await self.safe_get_room_users()
                candidates = [
                    u.username for u, _ in room_users
                    if u.id != self.highrise.my_id
                    and u.username in self.boss_player_hp
                ]
                if not candidates:
                    # Taunt once only — then keep waiting
                    if not taunt_fired:
                        self._chat(
                            f"<#ff4500>☠️ DARK LORD: Nobody dares face me?! 😈\n"
                            f"<#00ff00>🗡️ Type !attack to fight back!"
                        )
                        taunt_fired = True
                    continue

                target_name = random.choice(candidates)
                boss_dmg = random.randint(10, 30)
                cur_hp = self.boss_player_hp.get(target_name, 100)
                new_hp = max(0, cur_hp - boss_dmg)
                self.boss_player_hp[target_name] = new_hp

                hp_bar = self._boss_hp_bar()
                taunts = [
                    "☠️ DARK LORD: You cannot stop me!",
                    "😈 DARK LORD: Is that all you got?!",
                    "🔥 DARK LORD: FEEL MY WRATH!",
                    "💥 DARK LORD: Pathetic warriors!",
                    "⚡ DARK LORD: Your end is near!",
                ]
                self._chat(
                    f"<#ff0000>❤️‍🔥 Boss rages! 🔥 Attacks @{target_name}! -{boss_dmg} dmg\n"
                    f"<#ff4500>{random.choice(taunts)}\n"
                    f"<#ffd700>⚔️ Boss HP: {hp_bar} {self.boss_hp}/{self.boss_max_hp}"
                )

                # Check if all players wiped
                if all(hp <= 0 for hp in self.boss_player_hp.values()) and len(self.boss_player_hp) > 0:
                    self._chat(
                        f"<#ff0000>☠️ DARK LORD WINS! The room was DEFEATED! 💀\n"
                        f"<#ff4500>😈 DARK LORD: \"Bow before me!\"\n"
                        f"<#ffaa00>🔴 Boss had {self.boss_hp} HP remaining. Try again! 🗡️"
                    )
                    break

        except asyncio.CancelledError:
            pass
        except Exception as e:
            log_crash("_run_boss_fight", e)
            print(f"[Boss] Error: {e}")
        finally:
            self.boss_active = False
            self.boss_task   = None

    async def dance_beat_loop(self):
        all_emotes = self.emote_keys[:]

        while True:
            try:
                if not self.is_connected:
                    await asyncio.sleep(2)
                    continue
                if self.dance_floor and self.users_dancing_on_floor:
                    free_emotes = [k for k in all_emotes if self.emote_dict[k][0] not in self.paid_emotes]
                    emote_name = random.choice(free_emotes if free_emotes else all_emotes)
                    emote_data = self.emote_dict[emote_name]
                    emote_id   = emote_data[0]
                    duration   = float(emote_data[1])

                    self.dance_beat_start = time.time()
                    self.dance_floor_emote = emote_name
                    beat_call_time = time.monotonic()

                    # Get current room cache
                    room_users = list(self._room_cache)
                    _cached_room_ids = {u.id for u, _ in room_users}
                    
                    # Build position lookup: uid -> position
                    _position_map = {u.id: pos for u, pos in room_users}

                    stale = []
                    task_uids = []
                    for uid, active in list(self.users_dancing_on_floor.items()):
                        if not active:
                            continue
                        # Check 1: Still in room?
                        if uid not in _cached_room_ids:
                            stale.append(uid)
                            continue
                        # Check 2: Still on dancefloor?
                        # FIX #2 — treat missing position (None) as off-floor.
                        # Old code used `if user_pos and not is_on_floor(...)` which
                        # short-circuits to False when pos is None, accidentally keeping
                        # the user in task_uids and sending them an emote.
                        user_pos = _position_map.get(uid)
                        if not user_pos or not self.is_on_floor(user_pos, self.dance_floor):
                            # User stepped OFF dancefloor (or has no known position) - remove!
                            stale.append(uid)
                            continue
                        task_uids.append(uid)

                    # Send emotes one at a time with a 0.5s gap — sequential, not parallel.
                    # The old Semaphore(2)+0.25s sent 2 at once and caused rate-limit
                    # disconnects on crowded dance floors. Sequential sending is slower
                    # but never triggers the server-side force-close.
                    # FIX A — reduce concurrent batch size to prevent server force-close.
                    # BEAT_BATCH=20 fired 20 simultaneous send_emote calls on the same WebSocket.
                    # The Highrise server treated this as rate-limit abuse and closed the
                    # connection (CPU also spiked as all 20 callbacks resolved in one tick).
                    # Batch of 5 with 0.5s between batches:
                    #   120 users / 5 per batch × 0.5s = 12s — within the 12s min beat cycle.
                    BEAT_BATCH = 5
                    BEAT_PAUSE = 0.5
                    _transport_closing = False

                    async def _send_beat_one(uid):
                        nonlocal _transport_closing
                        if _transport_closing:
                            return
                        try:
                            await self.highrise.send_emote(emote_id, uid)
                        except Exception as result:
                            err_str = str(result).lower()
                            if "closing transport" in err_str or "not connected" in err_str:
                                self.is_connected = False
                                _transport_closing = True
                                print(f"[Beat] Transport closing — aborting beat tick")
                            elif "not free" in err_str or "not owned" in err_str or "emote" in err_str:
                                self._record_paid_emote(emote_id)
                                print(f"[PaidEmotes] Beat detected paid emote: {emote_id} | error: {result}")
                                # FIX E — paid emote error is emote-specific, NOT user-specific.
                                # Do NOT penalise the uid — they did nothing wrong.
                                # The emote is now in self.paid_emotes and will be skipped next beat.
                                stale.append(uid)
                                return
                            else:
                                print(f"[Beat] emote error for {uid}: {result}")
                                # Only user-specific errors (e.g. "target not in room") warrant
                                # the 60s re-entry cooldown.
                                self._floor_beat_errors[uid] = time.time()
                            stale.append(uid)

                    for _bi in range(0, len(task_uids), BEAT_BATCH):
                        if _transport_closing:
                            break
                        _batch = task_uids[_bi:_bi + BEAT_BATCH]
                        await asyncio.gather(*[_send_beat_one(u) for u in _batch])
                        if not _transport_closing and _bi + BEAT_BATCH < len(task_uids):
                            await asyncio.sleep(BEAT_PAUSE)

                    for uid in stale:
                        self.users_dancing_on_floor.pop(uid, None)

                    beat_elapsed = time.monotonic() - beat_call_time
                    raw_sleep = self._emote_sleep(emote_id, duration)
                    self.dance_beat_cycle = max(raw_sleep, 12.0)  # record actual cycle for auto_dance_on_floor sync
                    await asyncio.sleep(max(self.dance_beat_cycle - beat_elapsed, 0.5))  # min 12s between beats
                else:
                    await asyncio.sleep(1.0)

            except asyncio.CancelledError:
                print("[Beat] dance_beat_loop cancelled cleanly")
                return
            except Exception as e:
                log_crash("dance_beat_loop", e)
                print(f"[Beat] dance_beat_loop error: {e}")
                await asyncio.sleep(2.0)

    def is_on_floor(self, user_pos, floor_coords: dict) -> bool:
        """Check if user is on a floor area. Safely handles AnchorPosition (seated users)."""
        try:
            x = user_pos.x
            y = user_pos.y
            z = user_pos.z
        except AttributeError:
            # AnchorPosition (user is seated/anchored) — no x/y/z, skip them
            return False
        x_match = abs(x - floor_coords['x']) <= floor_coords.get('rx', 2)
        y_match = abs(y - floor_coords['y']) <= floor_coords.get('ry', 0.6)
        z_match = abs(z - floor_coords['z']) <= floor_coords.get('rz', 2)
        return x_match and y_match and z_match

    # ─────────────────────────────────────────────────────────────────
    #  FOLLOW LOOP (Fixed to match facing direction)
    # ─────────────────────────────────────────────────────────────────
    async def follow_loop(self):
        while self.following_user:
            try:
                await asyncio.sleep(2)
                if not self.following_user:
                    break
                room_users = await self.safe_get_room_users()
                target_pos = next((p for u, p in room_users if u.id == self.following_user), None)
                if target_pos is None:
                    self.following_user = None
                    self.following_username = None
                    break
                # Match the facing direction of the user being followed
                await self.highrise.walk_to(Position(
                    target_pos.x + 1.0,
                    target_pos.y,
                    target_pos.z,
                    target_pos.facing
                ))
            except asyncio.CancelledError:
                return
            except Exception as e:
                print(f"Error in follow_loop: {e}")
                await asyncio.sleep(2)

    # ─────────────────────────────────────────────────────────────────
    #  AUTO-TIP LOOP
    # ─────────────────────────────────────────────────────────────────
    async def auto_tip_loop(self, username: str):
        try:
            while self.auto_tip_enabled.get(username, False):
                interval = self.auto_tip_interval.get(username, 60)
                # Sleep in small chunks so stop is near-instant
                for _ in range(interval * 2):
                    if not self.auto_tip_enabled.get(username, False):
                        return
                    await asyncio.sleep(0.5)
                if not self.auto_tip_enabled.get(username, False):
                    return
                amount = self.auto_tip_amount.get(username, 1)
                try:
                    room_users = await self.safe_get_room_users()
                    eligible = [u for u, _ in room_users
                                if u.id != self.highrise.my_id and u.username != username]
                    if eligible:
                        recipient = random.choice(eligible)
                        gold = self.to_gold_bar(amount)
                        if not gold:
                            self._chat(f"❌ Auto-tip amount {amount}g not supported!")
                            self.auto_tip_enabled[username] = False
                            return
                        # Check wallet balance before tipping
                        balance = await self.get_wallet_gold()
                        if balance < amount:
                            self._chat("❌ Bot wallet is empty! Auto-tip stopped. 💸")
                            self.auto_tip_enabled[username] = False
                            return
                        await self.highrise.tip_user(recipient.id, gold)
                        self._chat(f"💰 Auto-tip: @{recipient.username} +{amount}g! 🎉")
                except Exception as e:
                    print(f"[AutoTip] Error: {e}")
        except asyncio.CancelledError:
            pass  # Task was hard-cancelled — clean exit
        finally:
            self.auto_tip_enabled.pop(username, None)
            self.auto_tip_tasks.pop(username, None)

    # ─────────────────────────────────────────────────────────────────
    #  LEADERBOARD
    # ─────────────────────────────────────────────────────────────────
    def _is_excluded_from_lb(self, username: str) -> bool:
        excluded = {
            self.owner_username.lower(),
            self.second_owner_username.lower(),
            "sekoriti_l7bib",
            "lterri",
            "t_pin",
            "Sekoriti_3lal",
        }
        return username.lower() in excluded

    # Colors per rank position for leaderboard rows
    LB_COLORS = {
        1: "f1c40f",   # 🥇 Gold
        2: "c0c0c0",   # 🥈 Silver
        3: "ff8c00",   # 🥉 Bronze/Orange
        4: "ff69b4",   # Pink
        5: "bf00ff",   # Purple
        6: "00cfff",   # Cyan
        7: "00e676",   # Green
        8: "ff4500",   # Red-orange
        9: "aaaaaa",   # Grey
        10: "ffffff",  # White
    }

    def get_leaderboard_text(self) -> list:
        """Return top-10 leaderboard split into three messages, excluding bots"""
        filtered = {u: p for u, p in self.user_ratings.items()
                    if not self._is_excluded_from_lb(u)}
        if not filtered:
            return ["📊 Leaderboard is empty!"]
        sorted_users = sorted(filtered.items(), key=lambda x: x[1], reverse=True)[:10]
        msgs = []
        # Msg 1: header + ranks 1-3
        lines1 = ["<#ffd700>🏆 MOSABA9A\n<#ff4500>Mosaba9a tsali mli 5 players iwaslo lv 30"]
        for i, (uname, pts) in enumerate(sorted_users[:3], 1):
            color = self.LB_COLORS.get(i, "ffffff")
            name = uname[:12]
            lv = self.get_level_info(pts)
            lines1.append(f"<#{color}>{self.get_rank_emoji(i)} {name} {lv['emoji']}Lv.{lv['level']} {lv['title']}")
        msgs.append("\n".join(lines1))
        # Msg 2: ranks 4-7
        if len(sorted_users) > 3:
            lines2 = ["<#00cfff>🏅 Rank 4-7"]
            for i, (uname, pts) in enumerate(sorted_users[3:7], 4):
                color = self.LB_COLORS.get(i, "ffffff")
                name = uname[:12]
                lv = self.get_level_info(pts)
                lines2.append(f"<#{color}>{self.get_rank_emoji(i)} {name} {lv['emoji']}Lv.{lv['level']} {lv['title']}")
            msgs.append("\n".join(lines2))
        # Msg 3: ranks 8-10
        if len(sorted_users) > 7:
            lines3 = ["<#9b59b6>🎖️ Rank 8-10"]
            for i, (uname, pts) in enumerate(sorted_users[7:], 8):
                color = self.LB_COLORS.get(i, "ffffff")
                name = uname[:12]
                lv = self.get_level_info(pts)
                lines3.append(f"<#{color}>{self.get_rank_emoji(i)} {name} {lv['emoji']}Lv.{lv['level']} {lv['title']}")
            msgs.append("\n".join(lines3))
        return msgs

    def get_tips_leaderboard_text(self) -> list:
        """Return top-10 tippers split into message chunks, excluding bots"""
        tippers = {u: t for u, t in self.tip_totals.items()
                   if t > 0 and not self._is_excluded_from_lb(u)}
        if not tippers:
            return ["💰 No tips recorded yet!"]
        sorted_users = sorted(tippers.items(), key=lambda x: x[1], reverse=True)[:10]
        msgs = []
        lines1 = ["<#ff8c00>💰 Top Tippers — Part 1/2 💰"]
        for i, (uname, count) in enumerate(sorted_users[:5], 1):
            color = self.LB_COLORS.get(i, "ffffff")
            lines1.append(f"<#{color}>{self.get_rank_emoji(i)} {uname} — {count}g")
        msgs.append("\n".join(lines1))
        if len(sorted_users) > 5:
            lines2 = ["<#ff69b4>💰 Top Tippers — Part 2/2 💰"]
            for i, (uname, count) in enumerate(sorted_users[5:], 6):
                color = self.LB_COLORS.get(i, "ffffff")
                lines2.append(f"<#{color}>{self.get_rank_emoji(i)} {uname} — {count}g")
            msgs.append("\n".join(lines2))
        return msgs

    # ─────────────────────────────────────────────────────────────────
    #  HELPERS
    # ─────────────────────────────────────────────────────────────────
    def get_rank_emoji(self, position: int) -> str:
        return {1: "🥇", 2: "🥈", 3: "🥉", 4: "4️⃣", 5: "5️⃣", 6: "6️⃣", 7: "7️⃣", 8: "8️⃣", 9: "9️⃣", 10: "🔟"}.get(position, "•")

    # ── LEVEL SYSTEM ─────────────────────────────────────────────────
    # 50 levels, curved XP (each level costs ~8% more than the last)
    # Level 1 = 50 XP  |  Level 50 ≈ 25 000 XP total
    _LEVELS = [
        # (min_xp_total, level_num, title, emoji, color)
        (0,     1,  "Newcomer",      "🌱", "aaaaaa"),
        (50,    2,  "Curious",       "🌱", "aaaaaa"),
        (110,   3,  "Explorer",      "🌿", "aaaaaa"),
        (180,   4,  "Wanderer",      "🌿", "88bb88"),
        (260,   5,  "Apprentice",    "🔰", "88bb88"),
        (350,   6,  "Apprentice II", "🔰", "88bb88"),
        (455,   7,  "Rookie",        "🥉", "cd7f32"),
        (575,   8,  "Rookie II",     "🥉", "cd7f32"),
        (710,   9,  "Rookie III",    "🥉", "cd7f32"),
        (865,  10,  "Rookie IV",     "🥉", "cd7f32"),
        (1040, 11,  "Fighter",       "⚔️",  "00cfff"),
        (1240, 12,  "Fighter II",    "⚔️",  "00cfff"),
        (1470, 13,  "Fighter III",   "⚔️",  "00cfff"),
        (1730, 14,  "Fighter IV",    "⚔️",  "00cfff"),
        (2025, 15,  "Warrior",       "🗡️",  "00aaff"),
        (2360, 16,  "Warrior II",    "🗡️",  "00aaff"),
        (2740, 17,  "Warrior III",   "🗡️",  "00aaff"),
        (3170, 18,  "Warrior IV",    "🗡️",  "00aaff"),
        (3655, 19,  "Knight",        "🛡️",  "5588ff"),
        (4200, 20,  "Knight II",     "🛡️",  "5588ff"),
        (4815, 21,  "Knight III",    "🛡️",  "5588ff"),
        (5505, 22,  "Knight IV",     "🛡️",  "5588ff"),
        (6280, 23,  "Guardian",      "🌟", "bf00ff"),
        (7145, 24,  "Guardian II",   "🌟", "bf00ff"),
        (8110, 25,  "Guardian III",  "🌟", "bf00ff"),
        (9185, 26,  "Guardian IV",   "🌟", "bf00ff"),
        (10380,27,  "Elite",         "💫", "9b59b6"),
        (11705,28,  "Elite II",      "💫", "9b59b6"),
        (13175,29,  "Elite III",     "💫", "9b59b6"),
        (14800,30,  "Elite IV",      "💫", "9b59b6"),
        (16595,31,  "Champion",      "🏆", "ffd700"),
        (18570,32,  "Champion II",   "🏆", "ffd700"),
        (20740,33,  "Champion III",  "🏆", "ffd700"),
        (23120,34,  "Champion IV",   "🏆", "ffd700"),
        (25730,35,  "Master",        "👑", "ff8c00"),
        (28580,36,  "Master II",     "👑", "ff8c00"),
        (31695,37,  "Master III",    "👑", "ff8c00"),
        (35090,38,  "Master IV",     "👑", "ff8c00"),
        (38790,39,  "Grandmaster",   "💎", "00e5ff"),
        (42815,40,  "Grandmaster II","💎", "00e5ff"),
        (47185,41,  "Grandmaster III","💎","00e5ff"),
        (51930,42,  "Grandmaster IV","💎", "00e5ff"),
        (57075,43,  "Legend",        "🔥", "ff4500"),
        (62650,44,  "Legend II",     "🔥", "ff4500"),
        (68685,45,  "Legend III",    "🔥", "ff4500"),
        (75215,46,  "Legend IV",     "🔥", "ff4500"),
        (82270,47,  "Mythic",        "⚡", "ff1493"),
        (89890,48,  "Mythic II",     "⚡", "ff1493"),
        (98115,49,  "Mythic III",    "⚡", "ff1493"),
        (107000,50, "The Untouchable","👹", "ff0000"),
    ]

    def get_level_info(self, xp: int) -> dict:
        """Return full level info dict for a given XP total."""
        level_data = self._LEVELS[0]
        for entry in self._LEVELS:
            if xp >= entry[0]:
                level_data = entry
            else:
                break
        min_xp, lvl, title, emoji, color = level_data

        # Find next level threshold
        idx = self._LEVELS.index(level_data)
        if idx + 1 < len(self._LEVELS):
            next_xp = self._LEVELS[idx + 1][0]
            progress = xp - min_xp
            needed   = next_xp - min_xp
        else:
            next_xp  = None
            progress = 0
            needed   = 0

        return {
            "level":    lvl,
            "title":    title,
            "emoji":    emoji,
            "color":    color,
            "min_xp":   min_xp,
            "next_xp":  next_xp,
            "progress": progress,
            "needed":   needed,
        }

    def get_level_str(self, xp: int) -> str:
        """Short display string: emoji Lv.23 Title"""
        info = self.get_level_info(xp)
        return f"{info['emoji']} Lv.{info['level']} {info['title']}"

    def get_rank_name(self, rating: int) -> str:
        """Legacy alias — returns level string for backward compat."""
        return self.get_level_str(rating)

    def format_time(self, seconds: float) -> str:
        hours = int(seconds // 3600)
        minutes = int((seconds % 3600) // 60)
        return f"{hours}h {minutes}m" if hours > 0 else f"{minutes}m"

    async def update_all_user_times(self):
        try:
            current_time = time.time()
            room_users = await self.safe_get_room_users()
            room_map = {u.id: u for u, _ in room_users}
            for user_id, join_time in list(self.user_join_times.items()):
                user = room_map.get(user_id)
                if user:
                    session_time = current_time - join_time
                    self.user_total_time[user.username] = \
                        self.user_total_time.get(user.username, 0) + session_time
                    self.user_join_times[user_id] = current_time
        except Exception as e:
            print(f"Error updating user times: {e}")

    def _guess_gender(self, username: str) -> str:
        """Return 'female', 'male', or 'neutral' based on username hints."""
        name = username.lower()
        for hint in self._female_hints:
            if hint in name:
                return 'female'
        for hint in self._male_hints:
            if hint in name:
                return 'male'
        # Ending heuristic: names ending in 'a' or 'e' tend female in Moroccan culture
        if name.endswith('a') or name.endswith('ia') or name.endswith('ina'):
            return 'female'
        return 'neutral'

    def _bot_compliment(self, username: str) -> str:
        """Pick a gender-appropriate compliment for a user."""
        gender = self._guess_gender(username)
        if gender == 'female':
            return random.choice(self.bot_compliments_female)
        elif gender == 'male':
            return random.choice(self.bot_compliments_male)
        else:
            return random.choice(self.bot_compliments_neutral)

    def add_rating_points(self, username: str, points: int):
        self.user_ratings[username] = self.user_ratings.get(username, 0) + points

    def _stat(self, username: str, field: str, amount: int = 1):
        """Increment a field in user_stats by amount."""
        s = self.user_stats.setdefault(username, {})
        s[field] = s.get(field, 0) + amount

    def update_stats(self, username: str, stat_type: str):
        # Only award passive points — stat counts removed to save disk space
        if stat_type in ('messages', 'emotes'):
            now = time.time()
            last_points = self.passive_cooldowns.get(username, 0)
            if now - last_points >= self.passive_cooldown_seconds:
                self.add_rating_points(username, 1)
                self.passive_cooldowns[username] = now

    async def check_cooldown(self, user: User) -> bool:
        now = time.time()
        last_time = self.user_cooldowns.get(user.id, 0)
        if now - last_time < self.cooldown_seconds:
            return False
        self.user_cooldowns[user.id] = now
        return True

    async def periodic_announcements(self):
        """Auto-post help tips and announcements"""
        tips = [
            "💡 Kteb !help bach tchof les commandes!",
            "⭐ Tip 30g+ bach tkhtar VIP greeting dyalk!",
            "👑 VIP: 30g (nhar), 100g (semana), 500g (dima)!",
            "🌟 Tip lbot bach tkhtar greeting dyalk!",
            "🎲 Jrb !truth, !dare, !roll, !flip!",
        ]
        
        help_tips = [
            "📖 Please Follow @highrisemaroc for room updates",
            "🎭 Tanamor o drama f room la 👀 li bgha lcalm itla3 vip ",
            "Dir !setgreeting b 30g o copy <#00affe>꧁<#00c2fe><#00d5fe>☬<#00fffc>M<#00fff5>år<#00ffe5>h<#00ffd5>ßå<#00e5e5> ß<#009999> your<#00affe>n<#00c2fe>a<#00d5fe>m<#00e8fd>e<#00fffc>☬꧂",
            "🎲 !roll|!flip|!truth|!dare|!joke|!riddle",
            "⭐ Check !ranks for rank system!",
            "<#00fff5>☠⚙️Bad language=automatic Ai Kick-Mute-> Ban, Khaliw room zwin b7alkom  ",
        ]
        
        await asyncio.sleep(150)
        counter = 0
        while True:
            await asyncio.sleep(300)
            try:
                if not self.is_connected:
                    continue
                counter += 1
                if counter % 2 == 0:
                    tip = random.choice(help_tips)
                    self._chat(tip)
                else:
                    announcement = random.choice(tips)
                    self._chat(announcement)
            except Exception as e:
                log_crash("periodic_announcements", e)
                print(f"Error in announcements: {e}")
                await asyncio.sleep(30)

    async def bot_brain(self):
        """Bot stays completely idle on join.
        Only starts doing an emote when owner runs !botemote N.
        bot_emote_loop handles the actual looping — this loop is now a no-op keeper."""
        while True:
            try:
                await asyncio.sleep(10)
            except asyncio.CancelledError:
                break

    # ─────────────────────────────────────────────────────────────────
    #  EVENTS
    # ─────────────────────────────────────────────────────────────────
    async def on_user_join(self, user: User, position: Position):
        try:
            now = time.time()
            self.user_join_times[user.id] = now
            self._stat(user.username, 'visits')
            _midnight = datetime.datetime.now().replace(hour=0,minute=0,second=0,microsecond=0).timestamp()
            if self.quest_day_start < _midnight:
                self.quest_day_unique_visitors = set()
                self.quest_day_playtime = 0.0
                self.quest_day_start = _midnight
            self.quest_day_unique_visitors.add(user.id)
            # Weekly reset check (Monday midnight)
            _monday = (datetime.datetime.now() - datetime.timedelta(days=datetime.datetime.now().weekday())).replace(hour=0,minute=0,second=0,microsecond=0).timestamp()
            if self.quest_week_start < _monday:
                self.quest_week_unique_visitors = set()
                self.quest_week_playtime = 0.0
                self.quest_week_start = _monday
            self.quest_week_unique_visitors.add(user.id)
            rating = self.user_ratings.get(user.username, 0)
            lv_info = self.get_level_info(rating)
            lv_str  = f"{lv_info['emoji']}Lv.{lv_info['level']}"
            vip_badge = " 👑 [VIP]" if self.has_vip_access(user.username) else ""

            if user.username in self.custom_greetings:
                self._chat(
                    f"⭐ [VIP] {user.username}{vip_badge} ({lv_str} {lv_info['title']}): {self.custom_greetings[user.username]}"
                )
            else:
                greetings = [
                    f"✨ <#ff8c00>Mrhba bik @{user.username}{vip_badge}! [{lv_str}] ✨",
                    f"🌟 <#9b59b6>Salam @{user.username}{vip_badge}! Labas 3lik? [{lv_str}]",
                ]
                self._chat(random.choice(greetings))

            # Single heart react — 2 was redundant and doubled the API cost per join.
            # Direct call is fine here (one per join event, not a loop).
            try:
                asyncio.create_task(self._safe_react("heart", user.id))
            except Exception as _re:
                pass  # non-fatal, ignore react failures on join

            # +5 join bonus — first time only, not every rejoin
            if user.username not in self.join_points_given:
                self.join_points_given.add(user.username)
                self.add_rating_points(user.username, 5)
            self._persist()

        except Exception as e:
            log_crash("on_user_join", e, f"user={user.username}")
            print(f"Error in on_user_join: {e}")

    async def on_user_leave(self, user: User):
        try:
            if user.id in self.user_join_times:
                session_time = time.time() - self.user_join_times[user.id]
                self.user_total_time[user.username] = \
                    self.user_total_time.get(user.username, 0) + session_time
                self.quest_day_playtime += session_time
                self.quest_week_playtime += session_time
                del self.user_join_times[user.id]

            self.vip_warned.discard(user.id)

            if self.following_user == user.id:
                self.following_user = None
                self.following_username = None

            # Cancel emote loop task immediately and clean up retry state
            self._stop_loop(user.id)
            self._loop_notinroom_count.pop(user.id, None)

            # Stop dancing if leaving and clear any beat error cooldown
            self.users_dancing_on_floor.pop(user.id, None)
            self._floor_beat_errors.pop(user.id, None)

            self._persist()

        except Exception as e:
            log_crash("on_user_leave", e)
            print(f"Error in on_user_leave: {e}")

    async def on_tip(self, sender: User, receiver: User, tip: CurrencyItem):
        try:
            if receiver.id == self.highrise.my_id:
                self.update_stats(sender.username, 'tips_given')
                self.add_rating_points(sender.username, int(tip.amount * 0.4))

                # ── 10g BONUS: +15 XP once per hour ─────────────────
                if tip.amount == 10:
                    now_t = time.time()
                    last_bonus = self.tip_bonus_cooldowns.get(sender.username, 0)
                    if now_t - last_bonus >= 3600:
                        self.tip_bonus_cooldowns[sender.username] = now_t
                        self.add_rating_points(sender.username, 15)
                        total_xp = self.user_ratings.get(sender.username, 0)
                        lv = self.get_level_info(total_xp)
                        try:
                            self._whisper(
                                sender.id,
                                f"⚡ BONUS! +4 XP (tip) +15 XP (bonus) = +19 XP!\n"
                                f"{lv['emoji']} Lv.{lv['level']} {lv['title']} — {total_xp} XP\n"
                                f"Nqder t3ti bonus mra kol sa3a! 🎁"
                            )
                        except Exception:
                            pass
                    else:
                        remaining = int(3600 - (now_t - last_bonus))
                        mins = remaining // 60
                        try:
                            self._whisper(
                                sender.id,
                                f"⏳ Bonus 10g mazal {mins} dqiqa — rja3 m3a sa3a! 💙"
                            )
                        except Exception:
                            pass
                try:
                    try:
                        await self.highrise.react("heart", sender.id)
                    except Exception:
                        pass
                except Exception:
                    pass

                # VIP ACCESS TIERED SYSTEM — cumulative tips so split tips still count
                prev_total = self.tip_totals.get(sender.username, 0)
                new_total = prev_total + tip.amount
                self.tip_totals[sender.username] = new_total

                vip_message = ""
                newly_got_vip = False  # Track if they just unlocked VIP this tip

                if sender.username in self.vip_permanent:
                    if new_total >= 30:
                        vip_message = "💎 Nta deja VIP permanent!"
                elif new_total >= 500:
                    self.vip_permanent.add(sender.username)
                    self.vip_timed.pop(sender.username, None)
                    vip_message = "🎉 VIP DIMA! RAK VIP PERMANENT! 🎉"
                    newly_got_vip = True
                elif new_total >= 100:
                    # Extend from current expiry if already active, otherwise from now
                    current_expiry = self.vip_timed.get(sender.username, time.time())
                    base = max(current_expiry, time.time())
                    self.vip_timed[sender.username] = base + (7 * 24 * 3600)
                    vip_message = f"👑 7 AYAM VIP ACCESS! (Total: {new_total}g) 👑"
                    newly_got_vip = prev_total < 100
                elif new_total >= 30:
                    current_expiry = self.vip_timed.get(sender.username, time.time())
                    base = max(current_expiry, time.time())
                    self.vip_timed[sender.username] = base + (24 * 3600)
                    vip_message = f"✨ 1 DAY VIP ACCESS! (Total: {new_total}g) ✨"
                    newly_got_vip = prev_total < 30
                    if sender.username not in self.contest_eligible:
                        self.contest_eligible.add(sender.username)
                        self._persist()
                        try:
                            self._whisper(
                                sender.id,
                                "🎫 Msjjl f mosaba9a! wsal lv 30 bach trab7 1000g! 🚀\n"
                                "Kteb !lb tchof ranks🏆"
                            )
                        except Exception:
                            pass
                elif new_total < 30:
                    remaining = 30 - new_total
                    vip_message = f"💡 Tip {remaining}g more for 1-day VIP + custom greeting! (Total: {new_total}g)"

                if tip.amount >= 100:
                    mega = self.gradient_text("MEGA TIP", "fire")
                    self._chat(
                        f"🔥 {mega}! @{sender.username} 3ta {tip.amount}g!\n"
                        f"{vip_message}"
                    )
                elif tip.amount >= 50:
                    wow = self.gradient_text("WOW", "cyan")
                    self._chat(
                        f"💎 {wow}! @{sender.username} 3ta {tip.amount}g!\n"
                        f"{vip_message if vip_message else ''}"
                    )
                else:
                    self._chat(
                        f"🎉 @{sender.username} 3ta {tip.amount}g! Shukran! 💙"
                        + (f"\n{vip_message}" if vip_message else "")
                    )

                # Greeting offer — show on first VIP unlock OR any tip from existing VIP
                is_vip_now = self.has_vip_access(sender.username)
                if newly_got_vip:
                    self._chat(
                        f"🎁 @{sender.username}, rak VIP! Kteb !setgreeting [greeting dyalk] "
                        f"bach twli t7yyed bik kol mara tdkhol! 👑"
                    )
                    if sender.username not in self.awaiting_greeting:
                        self.awaiting_greeting.append(sender.username)
                elif is_vip_now:
                    # Already VIP and tipped again — remind them they can update their greeting
                    current = self.custom_greetings.get(sender.username)
                    if current:
                        self._chat(
                            f"💙 @{sender.username} shukran 3la tip! "
                            f"Greeting dyalek daba: \"{current}\" — "
                            f"Baghi tbdla? Kteb !setgreeting [greeting jdid] 🔄"
                        )
                    else:
                        self._chat(
                            f"💙 @{sender.username} shukran 3la tip! "
                            f"Ma3ndakch greeting — kteb !setgreeting [greeting dyalk] bach t7yed bik! 👑"
                        )
                    if sender.username not in self.awaiting_greeting:
                        self.awaiting_greeting.append(sender.username)
            else:
                self.update_stats(sender.username, 'tips_given')
                self._chat(f"💝 @{sender.username} tipped @{receiver.username} {tip.amount}g!")

            self._persist()
        except Exception as e:
            log_crash("on_tip", e)
            print(f"Error in on_tip: {e}")

    async def on_reaction(self, user: User, receiver: User, reaction: str):
        try:
            # Block players from sending reactions to other players
            if receiver.id != self.highrise.my_id:
                try:
                    self._whisper(
                        user.id,
                        "🚫 Reactions disabled — focus on games & chat to earn XP! 💪"
                    )
                except Exception:
                    pass
                return

            if receiver.id == self.highrise.my_id:
                reactions_responses = {
                    'heart':  ['Nbghik nta! 💙', 'Baraka fik khoya!', 'Nta zwina! 💕'],
                    'thumbs': ['Nta mezyan!', 'Tbarkllah 3lik!', 'Top! 🔥'],
                    'clap':   ['Bravo !', 'Mezyan!', 'Tbarkallah! 💫'],
                    'wave':   ['Salam ', 'Labas?', 'Fin a sat! 😊'],
                }
                response = reactions_responses.get(reaction, ['Baraka fik! 😊', 'Mezyan! ✨'])
                self._chat(f"@{user.username} {random.choice(response)}")
                # Shared passive cooldown — max 1 pt per 90 seconds across chat/emote/reaction
                now = time.time()
                last = self.passive_cooldowns.get(user.username, 0)
                if now - last >= self.passive_cooldown_seconds:
                    self.add_rating_points(user.username, 1)
                    self.passive_cooldowns[user.username] = now
        except Exception as e:
            log_crash("on_reaction", e)
            print(f"Error in on_reaction: {e}")

    async def on_emote(self, user: User, emote_id: str, receiver: User | None):
        try:
            self.update_stats(user.username, 'emotes')
            # Throttle: max 1 fire react per user per 60s — on_emote fires on
            # EVERY emote event. Without a cooldown this is an unbounded API burst.
            if 'dance' in emote_id.lower():
                now = time.time()
                last = self.passive_cooldowns.get(f"_emote_react_{user.id}", 0)
                if now - last >= 60:
                    self.passive_cooldowns[f"_emote_react_{user.id}"] = now
                    try:
                        await self.highrise.react("fire", user.id)
                    except Exception:
                        pass
        except Exception as e:
            log_crash("on_emote", e)
            print(f"Error in on_emote: {e}")

    async def on_user_move(self, user: User, pos: Position):
        """Follow owner in real-time whenever they move."""
        # Detect if the bot itself got teleported to spawn — but do NOT update
        # bot_last_position here (FIX C).
        # Old code updated bot_last_position on every bot move event, which broke
        # keep_position_loop's drift detection: when the server respawns the bot to
        # spawn, on_user_move would immediately set bot_last_position = spawn, so
        # keep_position_loop would see dx=0, dz=0 and never walk the bot home.
        # Only position_saver_loop (every 60s) and !setpos should update bot_last_position.
        if user.id == self.highrise.my_id:
            return

        # ── FIXED: only stop loop on FIRST move event, not every pixel ────────
        # Highrise fires on_user_move dozens of times per second while walking.
        # The old code called _stop_loop on every single event = 50+ calls per walk.
        # Now: pop the flag immediately so only the first event triggers the stop.
        self.user_loop_emotes.pop(user.id, None)
        if self.looping_users.pop(user.id, False):
            self._stop_loop(user.id)

        # FIX #4 — real-time dance floor exit detection.
        # floor_monitor only checks every 10-25s (cache-based), so without this
        # the beat loop keeps sending emotes for up to 25s after a user walks off.
        # on_user_move fires immediately when the user moves, so we remove them here.
        if user.id in self.users_dancing_on_floor:
            if self.dance_floor and hasattr(pos, 'x'):
                if not self.is_on_floor(pos, self.dance_floor):
                    self.users_dancing_on_floor.pop(user.id, None)

        # ── FIXED: throttle follow walk_to — not every move event ─────────────
        # on_user_move fires ~10-30x/sec while target is walking.
        # Calling walk_to on every event = massive API hammering → rate limit → crash.
        # Throttle: only walk every 1.5s using a timestamp guard.
        if self.following_user == user.id:
            now = time.monotonic()
            last = getattr(self, '_follow_last_walk', 0.0)
            if now - last >= 1.5:
                self._follow_last_walk = now
                try:
                    await self.highrise.walk_to(Position(pos.x + 1.0, pos.y, pos.z, pos.facing))
                except Exception as e:
                    print(f"Error following on move: {e}")

    # ───────────����─────────────────────────────────────────────────────
    #  WHISPER HANDLER — Owner commands via private whisper
    # ─────────────────────────────────────────────────────────────────
    async def on_whisper(self, user: User, message: str):
        """Owner/mod whisper commands — fully private, invisible to room."""
        try:
            if not self.is_owner(user):
                # Non-owners get a polite private reply
                self._whisper(user.id, "🤫 Whisper commands are for owners only!")
                return
            await self._handle_owner_command(user, message, whisper=True)
        except Exception as e:
            log_crash("on_whisper", e)
            print(f"Error in on_whisper: {e}")

    async def _w(self, user: User, text: str, whisper: bool):
        """Send response as whisper or public chat depending on context."""
        if whisper:
            self._whisper(user.id, text)
        else:
            self._chat(text)

    async def _handle_owner_command(self, user: User, message: str, whisper: bool = False) -> bool:
        """
        Handle all owner-only commands.
        Returns True if a command was matched (so on_chat can return early).
        When whisper=True, all responses go to send_whisper instead of chat.
        """
        msg = message.strip()
        low = msg.lower()

        # ── !L @USER — Send 20 hearts or kisses ──────────────────
        if low.startswith('!l '):
            parts = msg.split()
            if len(parts) < 2:
                await self._w(user, "❌ Usage: !l @username", whisper)
                return True
            
            target_mention = parts[1].lstrip('@')
            
            # Find target user in room
            room_users = await self.safe_get_room_users()
            target_user = None
            for u, _ in room_users:
                if u.username.lower() == target_mention.lower():
                    target_user = u
                    break
            
            if not target_user:
                await self._w(user, f"❌ User @{target_mention} not found in room!", whisper)
                return True
            
            # Randomly choose between hearts or kisses
            reaction_type = random.choice(["heart", "kiss"])
            emoji = "❤️" if reaction_type == "heart" else "😘"
            
            await self._w(user, f"💕 Sending 20 {emoji} to @{target_user.username}...", whisper)

            # FIX: offload to a background task so the owner command handler
            # is not held for 6 seconds (20 reactions × 0.3s each) inline.
            async def _send_20_reactions():
                for i in range(20):
                    try:
                        await self.highrise.react(reaction_type, target_user.id)
                        await asyncio.sleep(0.3)
                    except Exception as e:
                        print(f"[!L] Failed to send reaction {i+1}/20: {e}")
                        if i < 5:
                            await self._w(user, f"⚠️ Stopped at reaction {i+1}/20", whisper)
                        break
                else:
                    await self._w(user, f"✅ Sent 20 {emoji} to @{target_user.username}!", whisper)

            asyncio.create_task(_send_20_reactions())
            return True

        if low == '!dawya':
            if self.dawya_active or self.auto_game_active:
                await self._w(user, "⚠️ Challenge deja active!", whisper)
            else:
                self.auto_game_active = True   # block scheduler from launching during this
                self.dawya_active = True
                self.dawya_claimed = False
                self.dawya_current_word = random.choice(self.dawya_words)
                announce = self.gradient_text("⚡ WORD CHALLENGE! ⚡", "fire")
                self._chat(
                    f"{announce}\n"
                    f"🏃 Awwel wa7ed ykteb '{self.dawya_current_word}' f chat "
                    f"ywl +3 nqat f leaderboard! 🏆"
                )
                async def _expire(word=self.dawya_current_word):
                    await asyncio.sleep(20)
                    if self.dawya_active and not self.dawya_claimed:
                        self.dawya_active = False
                        self.dawya_current_word = None
                        self._chat(f"⏰ Wa9t sala! Ma7ad kteb '{word}' 😅")
                    self.auto_game_active = False  # release lock after game ends
                asyncio.create_task(_expire())
            return True

        # ── !num — Admin triggers number guess game manually ──
        if low == '!num':
            if not self.is_owner_or_mod(user):
                await self._w(user, "❌ Admin only!", whisper)
                return True
            if self.numguess_active or self.auto_game_active:
                await self._w(user, "⚠️ A game is already active!", whisper)
                return True
            self.auto_game_active = True
            async def _run_num_manual():
                try:
                    await self._run_numguess()
                finally:
                    self.auto_game_active = False
            asyncio.create_task(_run_num_manual())
            return True

        # ── BOSS FIGHT — admin trigger ───────────────────────
        if low == '!boss':
            if not self.is_owner_or_mod(user):
                await self._w(user, "❌ Admin only!", whisper)
                return True
            if self.boss_active or self.auto_game_active:
                await self._w(user, "⚠️ A game is already active!", whisper)
                return True
            self.auto_game_active = True
            async def _run_boss_manual():
                try:
                    await self._run_boss_fight()
                finally:
                    self.auto_game_active = False
            asyncio.create_task(_run_boss_manual())
            return True

        # ── TRAP GAME — admin trigger ────────────────────────
        if low == '!trap':
            if not self.is_owner_or_mod(user):
                await self._w(user, "❌ Admin only!", whisper)
                return True
            if self.trap_active or self.auto_game_active:
                await self._w(user, "⚠️ A game is already active!", whisper)
                return True
            self.auto_game_active = True
            async def _run_trap_manual():
                try:
                    await self._run_trap_game()
                finally:
                    self.auto_game_active = False
            asyncio.create_task(_run_trap_manual())
            return True

        # ── MODERATOR MANAGEMENT ─────────────────────────────
        if low.startswith('!addmod '):
            target = msg[8:].strip().lstrip('@')
            self.moderators.add(target)
            self._persist()
            await self._w(user, f"🛡️ @{target} added as moderator!", whisper)
            return True

        if low.startswith('!removemod '):
            target = msg[11:].strip().lstrip('@')
            self.moderators.discard(target)
            self._persist()
            await self._w(user, f"✅ @{target} removed from moderators.", whisper)
            return True

        if low == '!modlist':
            if self.moderators:
                await self._w(user, f"🛡️ Moderators:\n{', '.join(sorted(self.moderators))}", whisper)
            else:
                await self._w(user, "🛡️ No moderators set.", whisper)
            return True

        # ── FOLLOW / STOP ────────────────────────────────────
        if low in ('follow', '!follow'):
            # Cancel existing follow task if any
            if hasattr(self, '_follow_task') and self._follow_task and not self._follow_task.done():
                self._follow_task.cancel()
            self.following_user = user.id
            self.following_username = user.username
            self._follow_task = asyncio.create_task(self.follow_loop())
            await self._w(user, f"🚶 Now following @{user.username}!", whisper)
            return True

        if low in ('stop', '!stop', '!unfollow'):
            self.following_user = None
            self.following_username = None
            if user.id in self.looping_users:
                self.looping_users[user.id] = False
                await asyncio.sleep(0.3)
                if user.id in self.looping_users:
                    del self.looping_users[user.id]
            await self._w(user, "🛑 Stopped.", whisper)
            return True

        # ── VIP FLOOR SETUP ──────────────────────────────────
        if low in ('!setvipfloor', '!setvip'):
            self.floor_setup['vip'] = {'step': 1, 'point1': None}
            await self._w(user,
                "👑 VIP Floor Setup — Step 1/2\n"
                "Walk to the FIRST corner of the VIP area\n"
                "then type: !vippoint", whisper)
            return True

        if low == '!vippoint':
            setup = self.floor_setup['vip']
            room_users = await self.safe_get_room_users()
            my_pos = next((p for u, p in room_users
                           if u.id == user.id), None)
            if my_pos is None or not hasattr(my_pos, 'x'):
                await self._w(user, "❌ Can't find your position. Try again.", whisper)
                return True
            if setup['step'] == 1:
                setup['point1'] = {'x': my_pos.x, 'y': my_pos.y, 'z': my_pos.z}
                setup['step'] = 2
                await self._w(user,
                    f"✅ Point 1 saved: ({my_pos.x:.1f}, {my_pos.y:.1f}, {my_pos.z:.1f})\n"
                    "Step 2/2: Walk to the OPPOSITE corner\n"
                    "then type: !vippoint", whisper)
            elif setup['step'] == 2:
                p1 = setup['point1']
                self.vip_floor = {
                    'x':  (p1['x'] + my_pos.x) / 2,
                    'y':  (p1['y'] + my_pos.y) / 2,
                    'z':  (p1['z'] + my_pos.z) / 2,
                    'rx': abs(p1['x'] - my_pos.x) / 2 + 0.5,
                    'ry': max(abs(p1['y'] - my_pos.y) / 2, 0.6),
                    'rz': abs(p1['z'] - my_pos.z) / 2 + 0.5,
                }
                setup['step'] = 0
                self._persist()
                await self._w(user,
                    f"✅ VIP Floor set!\n"
                    f"Center: ({self.vip_floor['x']:.1f}, {self.vip_floor['y']:.1f}, {self.vip_floor['z']:.1f})\n"
                    "👑 VIP members only!", whisper)
            else:
                await self._w(user, "⚠️ Start with !setvipfloor first.", whisper)
            return True

        # ── DANCE FLOOR SETUP ────────────────────────────────
        if low in ('!setdancefloor', '!setdance'):
            self.floor_setup['dance'] = {'step': 1, 'point1': None}
            await self._w(user,
                "🕺 Dance Floor Setup — Step 1/2\n"
                "Walk to the FIRST corner of the dance area\n"
                "then type: !dancepoint", whisper)
            return True

        if low == '!dancepoint':
            setup = self.floor_setup['dance']
            room_users = await self.safe_get_room_users()
            my_pos = next((p for u, p in room_users
                           if u.id == user.id), None)
            if my_pos is None or not hasattr(my_pos, 'x'):
                await self._w(user, "❌ Can't find your position. Try again.", whisper)
                return True
            if setup['step'] == 1:
                setup['point1'] = {'x': my_pos.x, 'y': my_pos.y, 'z': my_pos.z}
                setup['step'] = 2
                await self._w(user,
                    f"✅ Point 1 saved: ({my_pos.x:.1f}, {my_pos.y:.1f}, {my_pos.z:.1f})\n"
                    "Step 2/2: Walk to the OPPOSITE corner\n"
                    "then type: !dancepoint", whisper)
            elif setup['step'] == 2:
                p1 = setup['point1']
                self.dance_floor = {
                    'x':  (p1['x'] + my_pos.x) / 2,
                    'y':  (p1['y'] + my_pos.y) / 2,
                    'z':  (p1['z'] + my_pos.z) / 2,
                    'rx': abs(p1['x'] - my_pos.x) / 2 + 0.5,
                    'ry': max(abs(p1['y'] - my_pos.y) / 2, 0.6),
                    'rz': abs(p1['z'] - my_pos.z) / 2 + 0.5,
                }
                setup['step'] = 0
                self._persist()
                await self._w(user,
                    f"✅ Dance Floor set!\n"
                    f"Center: ({self.dance_floor['x']:.1f}, {self.dance_floor['y']:.1f}, {self.dance_floor['z']:.1f})\n"
                    "🕺 Everyone can dance here!", whisper)
            else:
                await self._w(user, "⚠️ Start with !setdancefloor first.", whisper)
            return True

        # ── FLOOR CLEAR ──────────────────────────────────────
        if low == '!clearvip':
            self.vip_floor = None
            self._persist()
            await self._w(user, "🗑️ VIP floor cleared!", whisper)
            return True

        if low == '!cleardance':
            self.dance_floor = None
            self.dance_floor_emote = None
            self._persist()
            await self._w(user, "🗑️ Dance floor cleared!", whisper)
            return True

        # ── FLOOR STATUS ─────────────────────────────────────
        if low == '!floorstatus':
            vip_s = (f"({self.vip_floor['x']:.1f}, {self.vip_floor['y']:.1f}, {self.vip_floor['z']:.1f})"
                     if self.vip_floor else "Not set")
            dan_s = (f"({self.dance_floor['x']:.1f}, {self.dance_floor['y']:.1f}, {self.dance_floor['z']:.1f})"
                     if self.dance_floor else "Not set")
            await self._w(user,
                f"🗺️ Floor Status:\n"
                f"👑 VIP Floor: {vip_s}\n"
                f"🕺 Dance Floor: {dan_s}", whisper)
            return True

        # ── ANNOUNCE ─────────────────────────────────────────
        if low.startswith('!announce '):
            self._chat(f"📢 ANNOUNCEMENT: {msg[10:].strip()}")
            if whisper:
                await self._w(user, "✅ Announcement sent!", whisper)
            return True

        # ── OWNER HELP ───────────────────────────────────────
        if low == '!ownercmds':
            await self._w(user,
                "👑 OWNER COMMANDS (whisper these!):\n"
                "follow / stop — follow/unfollow\n"
                "!addmod @u / !removemod @u\n"
                "!modlist\n"
                "!say [text] — bot speaks in chat\n"
                "!summon @user — tp user to you\n"
                "!summonall — tp everyone to you\n"
                "!party — everyone does same emote\n"
                "!bad — view bad word log\n"
                "!setvipfloor → !vippoint ×2\n"
                "!setdancefloor → !dancepoint ×2\n"
                "!clearvip / !cleardance\n"
                "!floorstatus\n"
                "!clearlb / !resetstats\n"
                "!setpos / !announce [msg]\n"
                "!hearts", whisper)
            return True

        # ── SET POSITION ─────────────────────────────────────
        if low == '!setpos':
            try:
                room_users = await self.safe_get_room_users()
                bot_pos = next((p for u, p in room_users if u.id == self.highrise.my_id), None)
                if bot_pos:
                    self.bot_last_position = {
                        'x': bot_pos.x, 'y': bot_pos.y,
                        'z': bot_pos.z,
                        'facing': getattr(bot_pos, 'facing', 'FrontRight')  # FIX D — AnchorPosition has no .facing
                    }
                    self._persist()
                    await self._w(user,
                        f"✅ Bot position saved!\n"
                        f"({bot_pos.x:.1f}, {bot_pos.y:.1f}, {bot_pos.z:.1f})\n"
                        "Bot will spawn here after reconnect!", whisper)
                else:
                    await self._w(user, "❌ Could not find bot position!", whisper)
            except Exception as e:
                print(f"Error setting position: {e}")
                await self._w(user, "❌ Error saving position!", whisper)
            return True

        # ── CLEAR LEADERBOARD ────────────────────────────────
        if low == '!paidemotes':
            if not self.paid_emotes:
                await self._w(user, "✅ No paid emotes recorded yet!", whisper)
            else:
                chunks = ["🚫 Paid emotes recorded:"]
                for eid in sorted(self.paid_emotes):
                    chunks.append(f"  {eid}")
                _paid_msg = "\n".join(chunks)
                if len(_paid_msg) > 250:
                    part = ["🚫 Paid emotes:"]
                    for eid in sorted(self.paid_emotes):
                        part.append(f"  {eid}")
                        if len("\n".join(part)) > 220:
                            await self._w(user, "\n".join(part[:-1]), whisper)
                            part = [part[-1]]
                    if part:
                        await self._w(user, "\n".join(part), whisper)
                else:
                    await self._w(user, _paid_msg, whisper)
            return True
        
        # ── RIDDLE MILESTONE RESET/SET ───────────────────────────
        if low.startswith('!riddlereset'):
            parts = msg.split()
            if len(parts) == 1:
                # Just reset to 0
                old_count = self.riddle_milestone_count
                self.riddle_milestone_count = 0
                await self._w(user, f"<#00ff00>✅ Riddle counter reset from {old_count} to 0!", whisper)
            else:
                # Set to specific number
                try:
                    new_val = int(parts[1])
                    if new_val < 0 or new_val >= self.riddle_milestone_target:
                        await self._w(user, f"<#ff0000>❌ Must be 0-{self.riddle_milestone_target-1}!", whisper)
                    else:
                        old_count = self.riddle_milestone_count
                        self.riddle_milestone_count = new_val
                        await self._w(user, f"<#00ff00>✅ Counter set from {old_count} to {new_val}!", whisper)
                except ValueError:
                    await self._w(user, "<#ff0000>❌ Usage: !riddlereset [number]", whisper)
            return True
        
        # ── RIDDLE MILESTONE CHECK (OWNER SECRET) ────────────────
        if low in ('!riddlecheck', '!riddleprogress'):
            remaining = self.riddle_milestone_target - self.riddle_milestone_count
            progress_bar = "🟩" * self.riddle_milestone_count + "⬜" * remaining
            await self._w(
                user,
                f"<#ffd700>🔐 SECRET RIDDLE PROGRESS 🔐\n"
                f"<#00cfff>Current: {self.riddle_milestone_count}/{self.riddle_milestone_target}\n"
                f"<#ff8c00>Remaining: {remaining} riddles\n"
                f"<#ffffff>{progress_bar}\n"
                f"<#00ff00>💰 Next winner gets 5 Gold Bars!",
                whisper
            )
            return True

        # ── DAILY QUESTS STATUS ──────────────────────────────────
        if low == '!quests':
            import datetime as _dtq
            now = time.time()
            _dt_now = _dtq.datetime.now()

            # ── Daily ─────────────────────────────────────────
            _midnight = _dt_now.replace(hour=0,minute=0,second=0,microsecond=0).timestamp()
            if self.quest_day_start < _midnight:
                self.quest_day_unique_visitors = set()
                self.quest_day_playtime = 0.0
                self.quest_day_start = _midnight
            _tomorrow = (_dt_now.replace(hour=0,minute=0,second=0,microsecond=0) + _dtq.timedelta(days=1)).timestamp()
            d_hours_left = max(0, (_tomorrow - now) / 3600)
            live_pt = sum(now - jt for jt in self.user_join_times.values())
            d_total_pt = self.quest_day_playtime + live_pt
            d_visitors = len(self.quest_day_unique_visitors)
            d_playtime_hrs = d_total_pt / 3600
            d_v = "✅" if d_visitors >= 50 else f"{d_visitors}/50"
            d_p = "✅" if d_playtime_hrs >= 2.5 else f"{d_playtime_hrs:.1f}/2.5h"

            # ── Weekly ────────────────────────────────────────
            _monday = (_dt_now - _dtq.timedelta(days=_dt_now.weekday())).replace(hour=0,minute=0,second=0,microsecond=0).timestamp()
            if self.quest_week_start < _monday:
                self.quest_week_unique_visitors = set()
                self.quest_week_playtime = 0.0
                self.quest_week_start = _monday
            _next_monday = (_monday + 7 * 86400)
            w_days_left = max(0, (_next_monday - now) / 86400)
            w_total_pt = self.quest_week_playtime + live_pt
            w_visitors = len(self.quest_week_unique_visitors)
            w_playtime_hrs = w_total_pt / 3600
            w_v = "✅" if w_visitors >= 350 else f"{w_visitors}/350"
            w_p = "✅" if w_playtime_hrs >= 17.5 else f"{w_playtime_hrs:.1f}/17.5h"

            await self._w(user,
                f"📊 ── DAILY QUESTS ({d_hours_left:.1f}h left) ──\n"
                f"👥 Unique visitors: {d_v}\n"
                f"⏱️ Total playtime:  {d_p}\n"
                f"\n"
                f"📅 ── WEEKLY QUESTS ({w_days_left:.1f}d left) ──\n"
                f"👥 Unique visitors: {w_v}\n"
                f"⏱️ Total playtime:  {w_p}",
                whisper
            )
            return True

        if low == '!clearlb':
            self.user_ratings = {}
            self._persist()
            await self._w(user, "🗑️ Leaderboard cleared!", whisper)
            return True

        # ── RESET ALL STATS ──────────────────────────────────
        if low == '!resetstats':
            self.user_ratings = {}
            self.tip_totals = {}
            self.user_total_time = {}
            self._persist()
            await self._w(user, "⚠️ ALL user stats reset!", whisper)
            return True

        # ── 100g CHALLENGE ───────────────────────────────────
        if low == '!go':
            if self.challenge_active:
                await self._w(user, "⚠️ Challenge kaydour deja! !stopgo bach tw9fha.", whisper)
                return True
            if not self.is_owner(user):
                return False
            self.challenge_active   = True
            self.challenge_scores   = {}
            self.challenge_answer   = None
            self.challenge_variants = []
            asyncio.create_task(self._run_challenge())
            return True

        # ── SET DINI TELEPORT SPOTS ──────────────────────────
        if low.startswith('!setdini'):
            parts = low.split()
            if len(parts) < 2 or not parts[1].isdigit():
                await self._w(user, "Usage: !setdini 1 (stand on spot first)", whisper)
                return True
            spot_num = int(parts[1])
            if spot_num < 1 or spot_num > 10:
                await self._w(user, "❌ Spot number must be 1-10", whisper)
                return True
            try:
                room_users = await self.safe_get_room_users()
                user_pos = next((p for u, p in room_users if u.id == user.id), None)
                if not user_pos or not hasattr(user_pos, 'x'):
                    await self._w(user, "❌ Could not get your position! Move first.", whisper)
                    return True
                self.dini_spots[str(spot_num)] = {
                    'x': user_pos.x, 'y': user_pos.y, 'z': user_pos.z,
                    'facing': getattr(user_pos, 'facing', 'FrontRight')
                }
                self._persist()
                await self._w(user, f"✅ Dini spot {spot_num} saved at ({user_pos.x:.1f}, {user_pos.y:.1f}, {user_pos.z:.1f})!", whisper)
            except Exception as e:
                await self._w(user, f"❌ Error: {e}", whisper)
            return True

        if low == '!dinilist':
            if not self.dini_spots:
                await self._w(user, "❌ No dini spots set yet! Use !setdini 1", whisper)
            else:
                lines = ["📍 Dini spots:"]
                for n in sorted(self.dini_spots.keys(), key=lambda x: int(x) if x.isdigit() else x):
                    s = self.dini_spots[str(n)]
                    lines.append(f"  {n}: ({s['x']:.1f}, {s['y']:.1f}, {s['z']:.1f})")
                await self._w(user, "\n".join(lines), whisper)
            return True

        if low.startswith('!cleardini'):
            parts = low.split()
            if len(parts) > 1 and parts[1].isdigit():
                n = int(parts[1])
                if str(n) in self.dini_spots:
                    del self.dini_spots[str(n)]
                    self._persist()
                    await self._w(user, f"🗑️ Dini spot {n} deleted!", whisper)
                else:
                    await self._w(user, f"❌ Spot {n} doesn't exist.", whisper)
            else:
                self.dini_spots = {}
                self._persist()
                await self._w(user, "🗑️ All dini spots cleared!", whisper)
            return True

        if low == '!stopgo':
            if not self.challenge_active:
                await self._w(user, "❌ Ma kayn challenge.", whisper)
                return True
            self.challenge_active   = False
            self.challenge_answer   = None
            self.challenge_variants = []
            self.challenge_scores   = {}
            self._chat("🛑 Mosaba9a w9fat! Better luck next time 👋")
            return True



        # ── HEARTS ───────────────────────────────────────────
        if low == '!hearts':
            room_users = await self.safe_get_room_users()
            targets = [u for u, _ in room_users if u.id != self.highrise.my_id]
            if not targets:
                await self._w(user, "❌ No users in room!", whisper)
                return True
            self._chat(f"💙 Sending blue hearts to everyone! ({len(targets)} users)")
            async def _do_hearts(tgts):
                for t in tgts:
                    await self._safe_react("heart", t.id)
            asyncio.create_task(_do_hearts(targets))
            return True

        # ── SET SPOT ─────────────────────────────────────────
        if low.startswith('!settap'):
            parts = low.split()
            try:
                room_users = await self.safe_get_room_users()
                user_pos = next((p for u, p in room_users if u.id == user.id), None)
                if not user_pos or not hasattr(user_pos, 'x'):
                    await self._w(user, "❌ Could not get your position! Move first.", whisper)
                    return True
                if len(parts) > 1 and parts[1].isdigit():
                    idx = int(parts[1]) - 1
                    while len(self.tap_game_spots) <= idx:
                        self.tap_game_spots.append(None)
                    self.tap_game_spots[idx] = (user_pos.x, user_pos.y, user_pos.z)
                    await self._w(user,
                        f"📍 Tap spot {idx+1} set at ({user_pos.x:.1f}, {user_pos.y:.1f}, {user_pos.z:.1f})!", whisper)
                else:
                    self.tap_game_spots.append((user_pos.x, user_pos.y, user_pos.z))
                    n = len(self.tap_game_spots)
                    await self._w(user,
                        f"📍 Tap spot {n} set at ({user_pos.x:.1f}, {user_pos.y:.1f}, {user_pos.z:.1f})!", whisper)
            except Exception as e:
                await self._w(user, f"❌ Error: {e}", whisper)
            return True

        # ── CLEAR SPOTS ──────────────────────────────────────
        if low == '!cleartaps':
            self.tap_game_spots = []
            self.tap_game_active = False
            await self._w(user, "🗑️ All tap spots cleared!", whisper)
            return True

        # ── LIST SPOTS ───────────────────────────────────────
        if low == '!listtaps':
            if not self.tap_game_spots:
                await self._w(user, "❌ No tap spots set!", whisper)
            else:
                valid_spots = [s for s in self.tap_game_spots if s]
                lines = [f"Tap {i+1}: ({x:.1f}, {y:.1f}, {z:.1f})" for i, (x, y, z) in enumerate(valid_spots)]
                msg = "Tap spots: " + " | ".join(lines)
                await self._w(user, msg, whisper)
            return True

        # ── SET SPOT RADIUS ──────────────────────────────────
        if low.startswith('!tapradius'):
            parts = low.split()
            if len(parts) > 1:
                try:
                    self.tap_game_radius = float(parts[1])
                    await self._w(user, f"✅ Spot radius set to {self.tap_game_radius}!", whisper)
                except ValueError:
                    await self._w(user, "❌ Use: !tapradius 1.5", whisper)
            return True

        # ── START SPOT GAME ──────────────────────────────────
        if low in ('!tapgame', '!g'):
            if self.tap_game_active or self.auto_game_active:
                await self._w(user, "⚠️ A game is already running! Wait for it to finish.", whisper)
                return True
            valid = [s for s in self.tap_game_spots if s is not None]
            if len(valid) < 1:
                await self._w(user, "Set at least 1 spot first! Use: !settap 1 (stand on spot first)", whisper)
                return True
            self.tap_game_active = True
            self.tap_game_task = asyncio.create_task(self.run_tap_game())
            return True

        # ── STOP SPOT GAME ───────────────────────────────────
        if low == '!stoptap':
            if not self.tap_game_active:
                await self._w(user, "❌ No tap game running!", whisper)
                return True
            self.tap_game_active = False
            if self.tap_game_task:
                self.tap_game_task.cancel()
                self.tap_game_task = None
            self._chat("🛑 Tap game stopped!")
            return True

        # ── SAY (bot speaks in chat as owner message) ────────────
        if low.startswith('!say '):
            text = msg[5:].strip()
            if text:
                self._chat(text)
            return True

        # ── SUMMON single user ────────────────────────────────────
        if low.startswith('!summon '):
            target_name = msg[8:].strip().lstrip('@')
            room_users = await self.safe_get_room_users()
            target = next((u for u, _ in room_users if u.username.lower() == target_name.lower()), None)
            if not target:
                await self._w(user, f"❌ @{target_name} not found in room!", whisper)
                return True
            # Find the owner's current position as the destination
            owner_pos = next((p for u, p in room_users if u.id == user.id), None)
            if owner_pos and hasattr(owner_pos, 'x'):
                try:
                    await self.highrise.teleport(target.id, Position(owner_pos.x, owner_pos.y, owner_pos.z + 1.0))
                    self._chat(f"📍 @{target.username} has been summoned!")
                except Exception as e:
                    await self._w(user, f"❌ Summon failed: {e}", whisper)
            else:
                await self._w(user, "❌ Could not get your position!", whisper)
            return True

        # ── SUMMON ALL users ──────────────────────────────────────
        if low == '!summonall':
            room_users = await self.safe_get_room_users()
            owner_pos = next((p for u, p in room_users if u.id == user.id), None)
            if not owner_pos or not hasattr(owner_pos, 'x'):
                await self._w(user, "❌ Could not get your position!", whisper)
                return True
            targets = [u for u, _ in room_users if u.id != self.highrise.my_id and u.id != user.id]
            if not targets:
                await self._w(user, "❌ No users to summon!", whisper)
                return True
            self._chat(f"📍 Summoning everyone! ({len(targets)} users)")
            async def _do_summon(tgts, opos):
                for t in tgts:
                    offset_x = random.uniform(-1.0, 1.0)
                    offset_z = random.uniform(-1.0, 1.0)
                    await self._safe_teleport(
                        t.id,
                        Position(opos.x + offset_x, opos.y, opos.z + offset_z)
                    )
            asyncio.create_task(_do_summon(targets, owner_pos))
            return True

        # ── PARTY (everyone does same random emote, then returns, bot claps all) ──
        if low == '!party':
            room_users = await self.safe_get_room_users()
            targets = [u for u, _ in room_users if u.id != self.highrise.my_id]
            if not targets:
                await self._w(user, "❌ No users in room for party!", whisper)
                return True
            # Pick one random emote for everyone
            party_emote_key = random.choice(self.emote_keys)
            party_emote_id  = self.emote_dict[party_emote_key][0]
            party_duration  = float(self.emote_dict[party_emote_key][1])
            self._chat(f"🎉 PARTY TIME! Everyone do the same emote! 🥳")
            async def _do_party(tgts, eid, dur):
                for t in tgts:
                    try:
                        await self.highrise.send_emote(eid, t.id)
                    except Exception as e:
                        print(f"[Party] Emote failed for {t.username}: {e}")
                    await asyncio.sleep(0.15)
                await asyncio.sleep(max(dur, 2.0))
                for t in tgts:
                    await self._safe_react("clap", t.id)
                self._chat("🎉 Party over! Claps for everyone! 👏")
            asyncio.create_task(_do_party(targets, party_emote_id, party_duration))
            return True

        # ── BAD WORD LOG (owner only) ─────────────────────────────
        if low == '!bad':
            if not self.bad_word_log:
                await self._w(user, "✅ No bad words recorded yet!", whisper)
                return True
            lines = ["🚫 BAD WORD LOG:"]
            for uname, words in sorted(self.bad_word_log.items()):
                role = "[MOD]" if words.get("__is_mod__") else "[USER]"
                word_parts = [f"{w}×{c}" for w, c in words.items() if not w.startswith("__")]
                lines.append(f"{role} {uname}: {', '.join(word_parts)}")
            # Split into chunks of max ~5 users per message
            chunk = []
            for line in lines:
                chunk.append(line)
                if len(chunk) >= 6:
                    await self._w(user, "\n".join(chunk), whisper)
                    chunk = []
                    await asyncio.sleep(0.5)
            if chunk:
                await self._w(user, "\n".join(chunk), whisper)
            return True

        # ── CLEAR VIOLATIONS FOR ONE USER ────────────────────────────
        if low.startswith('!clearviolations '):
            target_name = msg[17:].strip().lstrip('@')
            if target_name in self.bad_word_log:
                del self.bad_word_log[target_name]
                self._persist()
                await self._w(user, f"✅ Violations cleared for @{target_name}!", whisper)
            else:
                await self._w(user, f"❌ No violations found for @{target_name}.", whisper)
            return True

        # ── CLEAR ALL VIOLATIONS ──────────────────────────────────────
        if low == '!clearallviolations':
            count = len(self.bad_word_log)
            self.bad_word_log = {}
            self._persist()
            await self._w(user, f"✅ All violations cleared! ({count} users wiped)", whisper)
            return True

        # ── BOT EMOTE (owner sets which emote bot loops) ─────────────
        if low.startswith('!botemote '):
            parts = low.split()
            if len(parts) < 2 or not parts[1].isdigit():
                await self._w(user, "Usage: !botemote <number>  e.g. !botemote 5", whisper)
                return True
            idx = int(parts[1]) - 1
            if idx < 0 or idx >= len(self.emote_keys):
                await self._w(user, f"❌ Pick 1-{len(self.emote_keys)}", whisper)
                return True
            emote_name = self.emote_keys[idx]
            emote_data = self.emote_dict[emote_name]
            emote_id   = emote_data[0]
            duration   = float(emote_data[1])
            # Owner can use any emote for bot loop (including paid)
            # Cancel existing bot emote task
            if self.bot_emote_task and not self.bot_emote_task.done():
                self.bot_emote_task.cancel()
            self.bot_emote_id = emote_id
            self.bot_emote_task = asyncio.create_task(self.bot_emote_loop(emote_id, duration))
            await self._w(user, f"🤖 Bot now looping emote #{idx+1}: {emote_name}", whisper)
            return True

        if low == '!botemotestop':
            if self.bot_emote_task and not self.bot_emote_task.done():
                self.bot_emote_task.cancel()
            self.bot_emote_id = None
            self.bot_emote_task = None
            await self._w(user, "🛑 Bot emote loop stopped — random dance restored.", whisper)
            return True

        return False  # No owner command matched

    # ─────────────────────────────────────────────────────────────────
    #  RIDDLE ANSWER MATCHING HELPERS
    # ─────────────────────────────────────────────────────────────────
    @staticmethod
    def _levenshtein(a: str, b: str) -> int:
        """Fast Levenshtein distance between two strings."""
        if abs(len(a) - len(b)) > 4:
            return 99
        if a == b:
            return 0
        prev = list(range(len(b) + 1))
        for i, ca in enumerate(a, 1):
            curr = [i]
            for j, cb in enumerate(b, 1):
                curr.append(min(prev[j] + 1, curr[j - 1] + 1, prev[j - 1] + (ca != cb)))
            prev = curr
        return prev[-1]

    async def _pay_challenge_winner(self, winner_id: str, winner_name: str):
        """Tip challenge winner via gold bar API — retries every 60s if wallet low."""
        if winner_id in self._active_tip_tasks:
            print(f"[Challenge] Tip already running for {winner_name} — skipping")
            return
        self._active_tip_tasks.add(winner_id)
        prize = self.challenge_prize
        gold_bar = self.to_gold_bar(prize)
        if not gold_bar:
            self._chat(f"<#ff4500>⚠️ {prize}g is not a valid tip amount!")
            self._active_tip_tasks.discard(winner_id)
            return
        try:
            for attempt in range(10):
                try:
                    balance = await self.get_wallet_gold()
                    if balance >= prize:
                        await self.highrise.tip_user(winner_id, gold_bar)
                        self._chat(
                            f"<#00ff88>💰 @{winner_name} got {prize}g prize! Mabrook! 🎉"
                        )
                        return
                    else:
                        print(f"[Challenge] Wallet {balance}g < {prize}g — retry {attempt+1}/10 in 60s")
                        await asyncio.sleep(60)
                except Exception as e:
                    log_crash("_pay_challenge_winner", e)
                    print(f"[Challenge] Tip error: {e}")
                    await asyncio.sleep(30)
            self._chat(
                f"<#ff4500>⚠️ Couldn't pay @{winner_name} {prize}g — wallet empty. Pay manually!"
            )
        finally:
            self._active_tip_tasks.discard(winner_id)

    async def _run_challenge(self):
        """100g riddle challenge — first to answer challenge_target correct wins."""
        if not self.riddles:
            self._chat("Ma3ndnach riddles! Add swalouat.json.")
            self.challenge_active = False
            return
        self._chat(
            f"<#ffd700>🏆 MOSABA9A JADIDA BDAAT! 🏆\n"
            f"<#ff4500>💰 PRIZE: {self.challenge_prize}g — L'AWL LI JAWEB {self.challenge_target} SA7I7 KAYRBE7! 🎯\n"
            "<#00cfff>⚡ Jawbou f chat — YALLA! 🔥"
        )
        await asyncio.sleep(2)

        riddle_pool = list(range(len(self.riddles)))
        random.shuffle(riddle_pool)
        pool_pos = 0

        while self.challenge_active:
            if pool_pos >= len(riddle_pool):
                random.shuffle(riddle_pool)
                pool_pos = 0
            idx = riddle_pool[pool_pos]
            pool_pos += 1

            riddle   = self.riddles[idx]
            answer   = self.riddle_answers[idx]
            variants = self.riddle_variants[idx] if idx < len(self.riddle_variants) else []

            self.challenge_answer   = answer
            self.challenge_variants = variants

            self._chat(f"<#ffffff>🎯 {riddle}\n⏳ 20 sec!")

            # Wait up to 20s for an answer
            for _ in range(20):
                await asyncio.sleep(1)
                if not self.challenge_active:
                    return
                if self.challenge_answer is None:
                    break  # correct answer received — start next riddle immediately
            else:
                # Time's up
                self.challenge_answer = None
                saved_vars = list(self.challenge_variants)
                self.challenge_variants = []
                others = [v for v in saved_vars if v.lower() != answer.lower()]
                hint = f" / {' / '.join(others[:3])}" if others else ""
                try:
                    self._chat(f"⏰ Wa9t sala! Jawab: {answer}{hint}")
                except Exception:
                    pass
                await asyncio.sleep(3)


    @staticmethod
    def _clean_answer(raw: str) -> str:
        """Strip emojis, punctuation, extra whitespace — return plain lowercase text."""
        cleaned = raw.encode('ascii', 'ignore').decode('ascii')
        cleaned = re.sub(r'[^a-z0-9 ]', '', cleaned.lower())
        return cleaned.strip()

    def _riddle_answer_correct(self, user_input: str, correct_raw: str, variants: list = None) -> bool:
        user_clean    = re.sub(r'[^a-z0-9 ]', '', user_input.lower()).strip()
        correct_clean = self._clean_answer(correct_raw)

        if not user_clean or not correct_clean:
            return False

        # ── Darija prefix/phonetic normalization ──────────────────────
        def _normalize(s):
            s = re.sub(r'^(l|el|al|le)', '', s)
            s = s.replace('7', 'h').replace('9', 'q').replace('3', 'a')
            s = s.replace('kh', 'x').replace('gh', 'g').replace('ch', 'sh')
            s = re.sub(r'(.)\1+', r'\1', s)
            return s.strip()

        # ── Allowed Levenshtein distance scales with answer length ────
        def _max_dist(s):
            n = len(s)
            if n <= 3: return 0   # short: exact match only
            if n <= 5: return 1   # medium: 1 typo
            return 2              # long: max 2 typos

        def _matches(u, c):
            if not u or not c:
                return False
            if u == c:
                return True
            # User input must be at least 60% length of correct answer
            if len(u) < max(2, int(len(c) * 0.6)):
                return False
            return self._levenshtein(u, c) <= _max_dist(c)

        # ── Number answers ────────────────────────────────────────────
        if re.fullmatch(r'\d+', correct_clean):
            nums = re.findall(r'\d+', user_clean)
            return any(n == correct_clean for n in nums)

        # ── Detect if answer is pure English/French (no Darija digits in raw) ──
        _darija_raw = re.sub(r'[^a-zA-Z0-9]', '', correct_raw)
        _is_english_answer = not bool(re.search(r'[3789]', _darija_raw))

        # English/French answers: check exact match first, but still fall through to variants
        if _is_english_answer and re.fullmatch(r'[a-z ]+', correct_clean):
            if user_clean == correct_clean:
                return True
            # Don't return False here — check variants below

        if _matches(user_clean, correct_clean):
            return True

        # ── Normalized Darija match ───────────────────────────────────
        user_norm    = _normalize(user_clean)
        correct_norm = _normalize(correct_clean)
        if _matches(user_norm, correct_norm):
            return True

        # ── Multi-word: ALL key words must match ──────────────────────
        answer_words = [w for w in correct_clean.split() if len(w) > 2]
        user_words   = [w for w in user_clean.split()  if len(w) > 2]
        if len(answer_words) >= 2:
            matched = sum(
                1 for aw in answer_words
                if any(_matches(uw, aw) for uw in user_words)
            )
            if matched == len(answer_words):
                return True

        # ── Variants ─────────────────────────────────────────────────
        def _is_latin(v_raw, v_clean):
            """True if variant is English/French — no Darija digit markers in raw."""
            return not bool(re.search(r'[3789]', re.sub(r'[^a-zA-Z0-9]', '', v_raw)))

        if variants:
            for v in variants:
                v_clean = re.sub(r'[^a-z0-9 ]', '', v.lower()).strip()
                if not v_clean:
                    continue
                if _is_latin(v, v_clean):
                    # English/French variant — exact match only, no typos
                    if user_clean == v_clean:
                        return True
                else:
                    # Darija variant — allow typos + normalization
                    if _matches(user_clean, v_clean):
                        return True
                    v_norm = _normalize(v_clean)
                    if _matches(user_norm, v_norm):
                        return True

        return False

    # ─────────────────────────────────────────────────────────────────
    #  MAIN CHAT HANDLER
    # ─────────────────────────────────────────────────────────────────
    async def on_chat(self, user: User, message: str):
        try:
            # Guard: ignore bot's own messages to prevent infinite loops
            if user.id == self.highrise.my_id:
                return

            msg = message.strip()
            low = msg.lower()

            # ── SHORT MESSAGE SPAM FILTER ────────────────────────────
            # Block single-character noise from regular users.
            # Game shortcuts like "ee","aa" (boss attack) are 2+ chars,
            # so this only catches true spam (e.g. lone "a", "1", ".").
            if len(msg) <= 1 and not self.is_owner_or_mod(user):
                return

            self.update_stats(user.username, 'messages')

            # ── BAD LANGUAGE FILTER ───────────────────────────────────
            # Log bad words for ALL users (including mods), but only kick regular users
            low_stripped = re.sub(r'[\s\.\-_*]+', '', low)  # e.g. "z a m a l" → "zamal"
            found_bad = None
            for bad_word, pattern in self._bad_word_patterns:
                if pattern.search(low) or pattern.search(low_stripped):
                    found_bad = bad_word
                    break
            if found_bad:
                # Record in bad_word_log for every user (including mods)
                ulog = self.bad_word_log.setdefault(user.username, {})
                ulog[found_bad] = ulog.get(found_bad, 0) + 1
                if self.is_mod(user):
                    ulog["__is_mod__"] = True
                self._stat(user.username, 'bad_words')
                self._persist()

                if not self.is_owner_or_mod(user):
                    print(f"[MODERATION] Bad word from {user.username}: '{found_bad}' in: '{msg}'")
                    warns = self.bad_word_warns.get(user.username, 0) + 1
                    self.bad_word_warns[user.username] = warns

                    if warns == 1:
                        # First offence — short warning
                        try:
                            self._chat(f"⚠️ @{user.username} Please NO bad language ⚙️w1 ")
                        except Exception:
                            pass

                    elif warns == 2:
                        # Second offence — final warning
                        try:
                            self._chat(f"🚨 @{user.username} Last warning -> then mute 5m⚙️🔇")
                        except Exception:
                            pass

                    else:
                        # Third+ offence — mute 5 minutes (300 seconds)
                        self.bad_word_warns[user.username] = 0  # reset count after mute
                        try:
                            self._chat(f"🔇 @{user.username} muted 5 dqa2eq — bad language ☠️")
                        except Exception:
                            pass
                        try:
                            await self.highrise.moderate_room(user.id, "mute", 300)
                            print(f"[MODERATION] Muted {user.username} for 300s")
                        except TypeError:
                            try:
                                await self.highrise.moderate_room(user.id, "mute", moderationTime=300)
                            except Exception as e2:
                                print(f"[MODERATION] Mute failed (fallback): {e2}")
                        except Exception as e:
                            print(f"[MODERATION] Mute failed for {user.username}: {e}")
                else:
                    # Silently logged — mods/owner not punished
                    print(f"[MODERATION] Bad word logged (mod/owner) from {user.username}: '{found_bad}'")
                return

            # ── Personal whisper riddle answer check ─────────────────
            if not low.startswith('!') and hasattr(self, '_personal_riddles') and user.id in self._personal_riddles:
                entry = self._personal_riddles[user.id]
                if time.time() < entry['expires']:
                    _user_ans = low.strip().upper()
                    _correct  = entry['answer'].strip().upper()
                    _answered = (_user_ans == _correct) if entry['is_word'] else self._riddle_answer_correct(low, entry['answer'], entry['variants'])
                    if _answered:
                        self._personal_riddles.pop(user.id, None)
                        # Increment milestone
                        self.riddle_milestone_count += 1
                        if self.riddle_milestone_count >= self.riddle_milestone_target:
                            bravo_msgs = [
                                f"<#ffd700>🎊🏆 JACKPOT! @{user.username} answered the {self.riddle_milestone_target}th riddle! +50 XP +10 GOLD BARS 💰🏆",
                                f"<#ff8c00>🎊🏆 AMAZING! @{user.username} got the lucky riddle #{self.riddle_milestone_target}! +50 XP +10 GOLD BARS 💰🏆",
                                f"<#00cfff>🎊🏆 MILESTONE! @{user.username} hit riddle #{self.riddle_milestone_target}! +50 XP +10 GOLD BARS 💰🏆",
                            ]
                            self._chat(random.choice(bravo_msgs))
                            self.add_rating_points(user.username, 50)
                            self._stat(user.username, 'riddle_wins')
                            try:
                                await self.highrise.tip_user(user.id, "gold_bar_10")
                                self._chat(f"<#00ff00>✅ 10 Gold Bars sent to @{user.username}! 💰")
                            except Exception as tip_err:
                                self._chat(f"<#ff0000>❌ Failed to send gold: {tip_err}")
                            self.riddle_milestone_count = 0
                            self._chat(f"<#ffd700>🔄 Riddle counter reset! Next lucky #50 wins big! 🎯")
                        else:
                            bravo_msgs = [
                                f"<#ffd700>🏆 BRAVO @{user.username}! 🏆🧩 +3 XP 🌟",
                                f"<#ff8c00>🏆 BRAVO @{user.username}! 🏆🧩 +3 XP 🌟",
                                f"<#00cfff>🏆 BRAVO @{user.username}! 🏆🧩 +3 XP 🌟",
                                f"<#bf00ff>🏆 BRAVO @{user.username}! 🏆🧩 +3 XP 🌟",
                                f"<#ff4500>🏆 BRAVO @{user.username}! 🏆🧩 +3 XP 🌟",
                            ]
                            self._chat(random.choice(bravo_msgs))
                            self.add_rating_points(user.username, 3)
                            self._stat(user.username, 'riddle_wins')
                        try:
                            await self.highrise.react("clap", user.id)
                        except Exception:
                            pass
                        try:
                            self._whisper(user.id, f"✅ Sa7! Jawab: {entry['answer']} 🎉 +3 XP!")
                        except Exception:
                            pass
                        return

            # ── Riddle answer check ──────────────────────────────────
            if not low.startswith('!') and self.room_riddle_active and self.room_riddle_answer:
                _user_ans = low.strip().upper()
                _correct  = self.room_riddle_answer.strip().upper()
                _answered = (_user_ans == _correct) if self.room_riddle_is_word_puzzle else self._riddle_answer_correct(low, self.room_riddle_answer, self.room_riddle_variants)
                if _answered:
                    self.room_riddle_active = False
                    self.room_riddle_answer = None
                    self.room_riddle_variants = []
                    self.room_riddle_is_word_puzzle = False
                    
                    # ── INCREMENT MILESTONE COUNTER (SECRET) ─────────────
                    self.riddle_milestone_count += 1
                    
                    # ── CHECK IF 50TH RIDDLE (SURPRISE JACKPOT!) ────────
                    if self.riddle_milestone_count >= self.riddle_milestone_target:
                        # SURPRISE BONUS: 5 gold bars to the lucky winner!
                        bravo_msgs = [
                            f"<#ffd700>🎊🏆 JACKPOT! @{user.username} answered the {self.riddle_milestone_target}th riddle! +50 XP +10 GOLD BARS 💰🏆",
                            f"<#ff8c00>🎊🏆 AMAZING! @{user.username} got the lucky riddle #{self.riddle_milestone_target}! +50 XP +10 GOLD BARS 💰🏆",
                            f"<#00cfff>🎊🏆 MILESTONE! @{user.username} hit riddle #{self.riddle_milestone_target}! +50 XP +10 GOLD BARS 💰🏆",
                        ]
                        self._chat(random.choice(bravo_msgs))
                        self.add_rating_points(user.username, 50)
                        self._stat(user.username, 'riddle_wins')
                        
                        # Give 10 gold bars bonus
                        try:
                            await self.highrise.tip_user(user.id, "gold_bar_10")
                            self._chat(f"<#00ff00>✅ 10 Gold Bars sent to @{user.username}! 💰")
                        except Exception as tip_err:
                            self._chat(f"<#ff0000>❌ Failed to send gold: {tip_err}")
                            print(f"[TIP ERROR] Could not send 5 gold bars to {user.username}: {tip_err}")
                        
                        # Reset counter for next milestone
                        self.riddle_milestone_count = 0
                        self._chat(f"<#ffd700>🔄 Riddle counter reset! Next lucky #50 wins big! 🎯")
                    else:
                        # Normal riddle win - NO HINT about progress!
                        bravo_msgs = [
                            f"<#ffd700>🏆 BRAVO @{user.username}! 🏆🧩 +3 XP 🌟",
                            f"<#ff8c00>🏆 BRAVO @{user.username}! 🏆🧩 +3 XP 🌟",
                            f"<#00cfff>🏆 BRAVO @{user.username}! 🏆🧩 +3 XP 🌟",
                            f"<#bf00ff>🏆 BRAVO @{user.username}! 🏆🧩 +3 XP 🌟",
                            f"<#ff4500>🏆 BRAVO @{user.username}! 🏆🧩 +3 XP 🌟",
                        ]
                        self._chat(random.choice(bravo_msgs))
                        self.add_rating_points(user.username, 3)
                        self._stat(user.username, 'riddle_wins')
                    
                    try:
                        await self.highrise.react("clap", user.id)
                    except Exception:
                        pass
                    return

            # ── Hajaya answer check with Arabic spelling variants ─────────
            if not low.startswith('!') and self.room_hajaya_active and self.room_hajaya_answer:
                # Check answer with common Arabic spelling variants
                def normalize_arabic(text):
                    """Normalize Arabic text for flexible matching"""
                    # Remove common variations
                    normalized = text.lower().strip()
                    # Remove ال (the)
                    if normalized.startswith('ال'):
                        normalized = normalized[2:]
                    # Common letter variations
                    replacements = {
                        'ة': 'ه',  # taa marbuta -> haa
                        'ى': 'ي',  # alif maksura -> yaa
                        'أ': 'ا',  # hamza variations
                        'إ': 'ا',
                        'آ': 'ا',
                        'ؤ': 'و',
                        'ئ': 'ي',
                    }
                    for old, new in replacements.items():
                        normalized = normalized.replace(old, new)
                    return normalized
                
                # Normalize both answer and user input
                correct_answer = normalize_arabic(self.room_hajaya_answer)
                user_answer = normalize_arabic(low)
                
                if user_answer == correct_answer:
                    self.room_hajaya_active = False
                    self.room_hajaya_answer = None
                    bravo_msgs = [
                        f"<#ffd700>🏆 أحسنت @{user.username}! 🏆🧩 +3 XP 🌟",
                        f"<#ff8c00>🏆 ممتاز @{user.username}! 🏆🧩 +3 XP 🌟",
                        f"<#00cfff>🏆 برافو @{user.username}! 🏆🧩 +3 XP 🌟",
                        f"<#bf00ff>🏆 صحيح @{user.username}! 🏆🧩 +3 XP 🌟",
                        f"<#ff4500>🏆 بطل @{user.username}! 🏆🧩 +3 XP 🌟",
                    ]
                    self._chat(random.choice(bravo_msgs))
                    self.add_rating_points(user.username, 3)
                    self._stat(user.username, 'riddle_wins')
                    try:
                        await self.highrise.react("clap", user.id)
                    except Exception:
                        pass
                    return



            # ── !go CHALLENGE — answer check ─────────────────────────
            if not low.startswith('!') and self.challenge_active and self.challenge_answer:
                if self._riddle_answer_correct(low, self.challenge_answer, self.challenge_variants):
                    self.challenge_answer   = None
                    self.challenge_variants = []
                    uname = user.username
                    self.challenge_scores[uname] = self.challenge_scores.get(uname, 0) + 1
                    score     = self.challenge_scores[uname]
                    remaining = self.challenge_target - score
                    self._chat(
                        f"<#ffd700>✅ BRAVO @{uname}! {score}/{self.challenge_target} 🔥 "
                        f"({remaining} bach treb! 🎯)"
                    )
                    try:
                        await self.highrise.react("clap", user.id)
                    except Exception:
                        pass
                    if score >= self.challenge_target:
                        self.challenge_active   = False
                        self.challenge_answer   = None
                        self.challenge_scores   = {}
                        self.add_rating_points(uname, 10)
                        self._stat(uname, 'riddle_wins')
                        self._persist()
                        self._chat(
                            f"<#ffd700>👑👑👑 @{uname} WINNER! 👑👑👑\n"
                            f"<#ff4500>🏆 {self.challenge_prize}g w +10 XP! Mabrook! 🎊\n"
                            f"<#ffffff>Shokran l kol chi sharek! 💙"
                        )
                        try:
                            asyncio.create_task(self._safe_react("heart", user.id))
                        except Exception:
                            pass
                        asyncio.create_task(self._pay_challenge_winner(user.id, uname))
                    return

            # ── DINI L X — teleport player to saved spot ────────────
            _dini_match = re.match(r'^dini\s*l?\s*(\d+)$', low.strip())
            if _dini_match:
                spot_num = _dini_match.group(1)
                if not self.dini_spots:
                    self._whisper(user.id, "❌ Ma kayn l7ta blasa.")
                elif str(spot_num) not in self.dini_spots:
                    available = ", ".join(sorted(self.dini_spots.keys()))
                    self._whisper(user.id, f"❌ Spot {spot_num} ma kaynch. Available: {available}")
                else:
                    spot = self.dini_spots[str(spot_num)]
                    try:
                        await self.highrise.teleport(
                            user.id,
                            Position(float(spot['x']), float(spot['y']), float(spot['z']), str(spot.get('facing', 'FrontRight')))
                        )
                    except Exception as e:
                        self._whisper(user.id, f"❌ Teleport failed: {e}")
                return

            # ── WORD CHALLENGE — check before auto-responses ────────
            if self.dawya_active and not self.dawya_claimed and self.dawya_current_word and low.strip() == self.dawya_current_word:
                self.dawya_claimed = True
                self.dawya_active = False
                # NOTE: auto_game_active intentionally NOT cleared here.
                # Only auto_game_scheduler owns that flag — clearing it here
                # would let auto_tap_game_loop launch during the cooldown window.
                self.add_rating_points(user.username, 2)
                self._stat(user.username, 'word_wins')
                self._persist()
                winner_text = self.gradient_text(f"🏆 {user.username} WIN!", "gold")

                self._chat(
                    f"{winner_text}\n"
                    f"✅ @{user.username} kteb '{self.dawya_current_word}' l'awwel! +2 🎉\n"
                    f"📊 Total: {self.user_ratings.get(user.username, 0)}"
                )
                self.dawya_current_word = None
                return

            # ── NUMBER GUESS — answer check ───────────────────────────
            # Also silently consume ALL number inputs during active game
            # to prevent them triggering emote commands or auto-responses
            if self.numguess_active and self.numguess_answer is not None:
                try:
                    guess = int(low.strip())
                    
                    # ONE GUESS ONLY per player!
                    if user.username in self.numguess_guessed:
                        return  # Already guessed - silently ignore
                    
                    # Mark this player as having guessed
                    self.numguess_guessed.add(user.username)
                    
                    # Valid number typed during game — consume it regardless of correct/wrong
                    if guess == self.numguess_answer and len(self.numguess_winners) == 0:
                        # First and only correct guesser — end game immediately
                        self.numguess_winners.append(user.username)
                        self.numguess_active = False   # stop accepting further guesses
                        self.add_rating_points(user.username, 1)
                        self._stat(user.username, 'numguess_wins')
                        self._persist()
                        # Announce winner immediately (don't wait for sleep to end)
                        self._chat(
                            f"✅ The number was {self.numguess_answer or guess}!\n"
                            f"🏆 @{user.username} guessed it first — WIN 10g! 💰🎉"
                        )
                        # Pay 5g immediately while user is still in room
                        asyncio.create_task(self._pay_numguess_winner(user.username))
                    return  # always return — swallow the number, stop all further processing
                except ValueError:
                    pass  # not a number, fall through to normal handling

            # ── TRAP GAME — number pick handler ──────────────────────
            if self.trap_active and not low.startswith('!'):
                try:
                    pick = int(low.strip())
                    if 1 <= pick <= 11:
                        if user.username not in self.trap_picks:
                            self.trap_picks[user.username] = pick
                            try:
                                self._whisper(user.id, f"📝 Picked {pick}! Results soon... 🎲")
                            except Exception:
                                pass
                        return
                except ValueError:
                    pass

            # ── BOSS FIGHT — !attack handler + alternative commands ─────────────────────────
            if low in ('!attack', '!a', '!at', 'ee', 'aa', 'qq', 'ww', 'rr', 'tt', 'yy', 'uu', 'dd', 'ff', 'gg', 'hh', 'jj'):
                if not self.boss_active:
                    return
                now_ba = time.time()
                last_atk = self.boss_attack_cd.get(user.username, 0)
                if now_ba - last_atk < 3:
                    return  # 3s cooldown per player
                self.boss_attack_cd[user.username] = now_ba
                dmg = random.randint(5, 25)
                self.boss_hp = max(0, self.boss_hp - dmg)
                hp_bar = self._boss_hp_bar()
                
                if self.boss_hp == 0:
                    # INCREMENT BOSS KILL COUNTER
                    self.boss_kills_count += 1
                    
                    # CHECK IF 15TH BOSS KILL (JACKPOT!)
                    if self.boss_kills_count >= 15:
                        # BONUS: 5 gold bars to the final blow player!
                        self._chat(
                            f"<#00ff00>🗡️ @{user.username} strikes! 💥 -{dmg} dmg — FATAL BLOW!\n"
                            f"<#ff0000>☠️ DARK LORD has been DEFEATED! 💀\n"
                            f"<#ffff00>🎊 JACKPOT! 15TH BOSS KILL! 🎊\n"
                            f"<#00ff00>💰 @{user.username} gets 5 GOLD BARS for the final blow! 💰\n"
                            f"<#00ffff>🏆 Everyone gets +100 XP! 🎉🎊"
                        )
                        # Give 5 gold bars to final blow player
                        try:
                            await self.highrise.tip_user(user.id, "gold_bar_5")
                            self._chat(f"<#00ff00>✅ 5 Gold Bars sent to @{user.username}! 💰")
                        except Exception as tip_err:
                            self._chat(f"<#ff0000>❌ Failed to send gold: {tip_err}")
                            print(f"[BOSS BONUS] Could not send 5 gold bars to {user.username}: {tip_err}")
                        # Reset counter
                        self.boss_kills_count = 0
                        self._chat(f"<#ffd700>🔄 Boss counter reset! Next jackpot at 15 kills! 🎯")
                    else:
                        # Normal boss kill (not milestone)
                        remaining = 15 - self.boss_kills_count
                        self._chat(
                            f"<#00ff00>🗡️ @{user.username} strikes! 💥 -{dmg} dmg — FATAL BLOW!\n"
                            f"<#ff0000>☠️ DARK LORD has been DEFEATED! 💀\n"
                            f"<#00cfff>💰 @{user.username} gets 5g for the final blow! 🎁\n"
                            f"<#00ffff>🏆 The room WON! Everyone gets +100 XP! 🎉🎊\n"
                            f"<#ffaa00>📊 Boss kills: {self.boss_kills_count}/15 ({remaining} until jackpot!)"
                        )
                        # Give 5g to final blow player
                        try:
                            await self.highrise.tip_user(user.id, "gold_bar_5")
                        except Exception as tip_err:
                            self._chat(f"<#ff0000>❌ Failed to send 5g to @{user.username}: {tip_err}")
                            print(f"[BOSS] Could not send 5g to {user.username}: {tip_err}")
                    
                    # Give XP to all players who participated
                    for uname in list(self.boss_player_hp.keys()):
                        self.add_rating_points(uname, 100)
                    self._persist()
                    self.boss_active = False
                    if self.boss_task and not self.boss_task.done():
                        self.boss_task.cancel()
                else:
                    self._chat(
                        f"<#00ff00>🗡️ @{user.username} strikes! 💥 -{dmg} dmg\n"
                        f"<#ffd700>⚔️ Boss HP: {hp_bar} {self.boss_hp}/{self.boss_max_hp}"
                    )
                    # Register player if first attack
                    if user.username not in self.boss_player_hp:
                        self.boss_player_hp[user.username] = 100
                return

            # ── Auto-responses — only fire if not a command ──────────
            if not low.startswith('!'):
                # FIX: per-user 4s cooldown on auto-responses.
                # Without this, 40 users saying "salam" at once queues 40 chat
                # messages instantly, creating a 40-second backlog.
                _ar_key = f"_ar_{user.id}"
                _ar_now = time.time()
                if _ar_now - self.passive_cooldowns.get(_ar_key, 0) >= 4:
                    self.passive_cooldowns[_ar_key] = _ar_now
                    # ── BOT trigger → gender-aware compliment ────────────
                    if 'bot' in low:
                        compliment = self._bot_compliment(user.username)
                        self._chat(f"@{user.username} {compliment}")
                        return
                    for trigger, responses in self.auto_responses.items():
                        if not responses:
                            continue
                        if trigger in low:
                            response = random.choice(responses)
                            self._chat(f"@{user.username} {response}")
                            return

            # ── Custom greeting setter ────────────────────────────────
            # Method 1: !setgreeting [text] — any VIP user can use this anytime
            if low.startswith('!setgreeting '):
                greeting_text = msg[13:].strip()
                if not self.has_vip_access(user.username):
                    self._chat(f"❌ @{user.username} khssek tkoun VIP bach tdir greeting dyalk! 💎")
                    return
                if not greeting_text:
                    self._chat(f"❌ @{user.username} kteb: !setgreeting [message dyalk] 📝")
                    return
                if len(greeting_text) > 150:
                    self._chat(f"❌ @{user.username} message twil bzaf! Max 150 characters.")
                    return
                self.custom_greetings[user.username] = greeting_text
                if user.username in self.awaiting_greeting:
                    self.awaiting_greeting.remove(user.username)
                self._persist()
                success_msg = f"✅ {self.gradient_text(f'VIP Greeting t7fad l @{user.username}!', 'green')} 🌟"
                self._chat(success_msg)
                return

            # Method 2: !set [text] — only for users in awaiting_greeting list (after tipping)
            if user.username in self.awaiting_greeting and low.startswith('!set '):
                greeting_text = msg[5:].strip()
                if not greeting_text:
                    error_msg = f"❌ {self.gradient_text('Khssek tkteb message! Dir !set [Message dyalk]', 'fire')}"
                    self._chat(error_msg)
                    return
                if len(greeting_text) > 150:
                    error_msg = f"❌ {self.gradient_text('Message twil bzaf! Max 150 characters.', 'fire')}"
                    self._chat(error_msg)
                    return
                self.custom_greetings[user.username] = greeting_text
                self.awaiting_greeting.remove(user.username)
                self._persist()
                success_msg = f"✅ {self.gradient_text(f'VIP Greeting t7fad l @{user.username}!', 'green')} 🌟"
                self._chat(success_msg)
                return

            # ═══════════════════════════════════════════════════════════
            #  OWNER-ONLY COMMANDS (also available via whisper — see on_whisper)
            # ═══════════════════════════════════════════════════════════
            if self.is_owner(user):
                matched = await self._handle_owner_command(user, message, whisper=False)
                if matched:
                    return

            # ═══════════════════════════════════════════════════════════
            #  PUBLIC COMMANDS
            # ═══════════════════════════════════════════════════════════

            if not self.is_owner_or_mod(user):
                if not await self.check_cooldown(user):
                    return

            # ── HELP ─────────────────────────────────────────────────
            if low == '!help':
                self._chat(
                    "🤖 COMMANDS 1/3\n"
                    "!tip @u 5g|!tipall 5g\n"
                    "!autotip 5g 60s|!stopautotip\n"
                    "👑 30g=1d|100g=7d|500g=dima\n"
                    "!vipstatus | !help2 for more"
                )
                return

            if low == '!help2':
                self._chat(
                    "🤖 BOT COMMANDS (2/3)\n"
                    "🎭 EMOTES:\n"
                    f"1-{len(self.emote_keys)} - Do emote\n"
                    "loop N - Loop emote by number\n"
                    "[name] - Do emote by name\n"
                    "loop [name] - Loop by name\n"
                    "stop / 0 - Stop loop\n\n"
                    "🗺️ FLOORS:\n"
                    "!vipfloor - TP to VIP\n"
                    "!dancefloor - TP to dance\n\n"
                    "Type !help3 for more"
                )
                return

            if low in ('!help3', '!commands'):
                self._chat(
                    "🤖 COMMANDS 3/3\n"
                    "!stats|!rank|!ranks|!lb\n"
                    "!tiplb|!time|!tt @u\n"
                    "!joke|!riddle|!dare\n"
                    "!truth|!roll|!flip"
                )
                return

            # ── VIP STATUS ───────────────────────────────────────────
            if low == '!vipstatus':
                status = self.get_vip_status_text(user.username)
                self._chat(f"👑 VIP Status for @{user.username}:\n{status}")
                return



            # ── WALLET BALANCE ────────────────────────────────────
            if low in ('!wallet', '!balance', '!gold', '!flous'):
                balance = await self.get_wallet_gold()
                if self.is_owner(user):
                    self._chat(f"3andi ghi had chwiya d lgold driwicha ana 💰: {balance}g")
                else:
                    self._chat(f"@{user.username} 💰 Bot wallet: {balance}g")
                return

            # ── TIP @USER ────────────────────────────────────────────
            # Fix: use exact match prefix '!tip @' to avoid clashing with !tipall
            if low.startswith('!tip ') and not low.startswith('!tipall'):
                if not self.is_owner(user):
                    self._chat("❌ Only the owner can use !tip!")
                    return
                parts = msg.split()
                if len(parts) >= 3:
                    try:
                        target_username = parts[1].lstrip('@')
                        # Accept both "5" and "5g"
                        amount = int(parts[2].replace('g', '').replace('G', ''))
                        if amount <= 0:
                            self._chat("❌ Amount must be positive!")
                            return
                        # Find target in room
                        room_users = await self.safe_get_room_users()
                        target_user = next((u for u, _ in room_users
                                            if u.username.lower() == target_username.lower()), None)
                        if not target_user:
                            self._chat(f"❌ @{target_username} not found in room!")
                            return
                        gold = self.to_gold_bar(amount)
                        if not gold:
                            self._chat(
                                f"❌ {amount}g not supported!\nUse: 1, 5, 10, 50, 100, 500, 1000, 5000, 10000"
                            )
                            return
                        # Check wallet balance before tipping
                        balance = await self.get_wallet_gold()
                        if balance < amount:
                            self._chat(f"❌ Bot wallet is empty! Can't tip @{target_username}. 💸")
                            return
                        self._chat(f"💸 Tipping @{target_username} {amount}g... ⏳")
                        await self.highrise.tip_user(target_user.id, gold)
                        self._chat(f"✅ @{target_username} received {amount}g! 💰")
                    except ValueError:
                        self._chat("❌ Invalid amount! Use: !tip @user 5")
                    except Exception as e:
                        self._chat(f"❌ Tip failed: {e}")
                        print(f"[Tip] Error: {e}")
                else:
                    self._chat("Usage: !tip @username 5")
                return

            # ── TIP ALL ──────────────────────────────────────────────
            if low.startswith('!tipall'):
                if not self.is_owner(user):
                    self._chat("❌ Only the owner can use !tipall!")
                    return
                parts = msg.split()
                if len(parts) >= 2:
                    try:
                        amount = int(parts[1].replace('g', '').replace('G', ''))
                        if amount <= 0:
                            self._chat("❌ Amount must be positive!")
                            return
                        room_users = await self.safe_get_room_users()
                        eligible = [u for u, _ in room_users
                                    if u.id != self.highrise.my_id and u.username != user.username]
                        if not eligible:
                            self._chat("❌ No other users in room!")
                            return
                        total = amount * len(eligible)
                        # Check wallet balance before starting
                        balance = await self.get_wallet_gold()
                        if balance < total:
                            self._chat(
                                f"❌ Bot wallet is empty or insufficient! Need {total}g but only have {balance}g. 💸"
                            )
                            return
                        self._chat(
                            f"💸 Tipping {len(eligible)} users {amount}g each ({total}g total)... ⏳"
                        )
                        tipped = 0
                        failed = 0
                        for target in eligible:
                            try:
                                gold = self.to_gold_bar(amount)
                                if not gold:
                                    self._chat(f"❌ {amount}g not supported! Use: 1,5,10,50,100,500,1000")
                                    return
                                await self.highrise.tip_user(target.id, gold)
                                tipped += 1
                                # FIX: removed per-user progress chat message.
                                # Old: 120 users → 120 public messages queued = 2-min chat backlog.
                                # Now: only the final summary is sent to public chat.
                                await asyncio.sleep(0.8)
                            except Exception as e:
                                failed += 1
                                print(f"[TipAll] Failed for {target.username}: {e}")
                        self._chat(
                            f"🎉 Done! Tipped {tipped} users {amount}g each!"
                            + (f" ({failed} failed)" if failed else "")
                        )
                    except ValueError:
                        self._chat("❌ Invalid amount! Use: !tipall 5")
                    except Exception as e:
                        self._chat(f"❌ TipAll failed: {e}")
                        print(f"[TipAll] Error: {e}")
                else:
                    self._chat("Usage: !tipall 5")
                return

            # ── AUTO-TIP ─────────────────────────────────────────────
            if low.startswith('!autotip '):
                if not self.is_owner(user):
                    self._chat("❌ Only the owner can use !autotip!")
                    return
                parts = msg.split()
                if len(parts) >= 3:
                    try:
                        amount = int(parts[1].replace('g', '').replace('G', ''))
                        interval_raw = parts[2]
                        interval = int(interval_raw.replace('s', '').replace('m', ''))
                        if 'm' in interval_raw:
                            interval *= 60
                        if amount <= 0 or interval <= 0:
                            self._chat("❌ Amount and interval must be positive!")
                            return
                        if interval < 30:
                            self._chat("❌ Minimum interval is 30 seconds!")
                            return
                        # Cancel any existing task first
                        if user.username in self.auto_tip_tasks:
                            self.auto_tip_tasks[user.username].cancel()
                        self.auto_tip_enabled[user.username] = True
                        self.auto_tip_amount[user.username] = amount
                        self.auto_tip_interval[user.username] = interval
                        task = asyncio.create_task(self.auto_tip_loop(user.username))
                        self.auto_tip_tasks[user.username] = task
                        self._chat(
                            f"✅ Auto-tip ON! Bot tips {amount}g every {interval}s to random users!"
                        )
                    except ValueError:
                        self._chat("❌ Invalid format! Use: !autotip 5 60s")
                else:
                    self._chat("Usage: !autotip 5 60s (or 1m)")
                return

            if low == '!stopautotip':
                if not self.is_owner(user):
                    self._chat("❌ Only the owner can use !stopautotip!")
                    return
                if user.username in self.auto_tip_tasks or self.auto_tip_enabled.get(user.username):
                    # Hard cancel the task
                    task = self.auto_tip_tasks.pop(user.username, None)
                    if task and not task.done():
                        task.cancel()
                    # Clear all state
                    self.auto_tip_enabled.pop(user.username, None)
                    self.auto_tip_amount.pop(user.username, None)
                    self.auto_tip_interval.pop(user.username, None)
                    self._chat(f"🛑 Auto-tip STOPPED for @{user.username}!")
                else:
                    self._chat("❌ No active auto-tip found.")
                return

            if low == '!autostatus':
                if self.auto_tip_enabled.get(user.username):
                    amount = self.auto_tip_amount.get(user.username, 0)
                    interval = self.auto_tip_interval.get(user.username, 0)
                    self._chat(
                        f"✅ Auto-tip ACTIVE\n"
                        f"Tipping {amount}g every {interval}s from bot wallet!"
                    )
                else:
                    self._chat(f"❌ Auto-tip not active for @{user.username}")
                return

            # ── FLOORS ───────────────────────────────────────────────
            if low in ('!vipfloor', 'vip'):
                if self.has_vip_access(user.username):
                    if self.vip_floor:
                        await self.highrise.teleport(
                            user.id,
                            Position(self.vip_floor['x'], self.vip_floor['y'], self.vip_floor['z'])
                        )
                        self._chat(f"👑 @{user.username} → VIP Floor! ✨")
                    else:
                        self._chat("VIP floor not set yet!")
                else:
                    self._chat(
                        f"@{user.username}, VIP access required!\n"
                        f"💎 30g = 1 day | 100g = 7 days | 500g = Permanent"
                    )
                return

            if low == '!dancefloor':
                if self.dance_floor:
                    await self.highrise.teleport(
                        user.id,
                        Position(self.dance_floor['x'], self.dance_floor['y'], self.dance_floor['z'])
                    )
                    self._chat(f"🕺 @{user.username} teleported to dance floor!")
                else:
                    self._chat("Dance floor not set yet!")
                return



            # ── LEADERBOARD ──────────────────────────────────────────
            if low in ('!lb', 'top', 'lb'):
                # If not registered in contest — whisper them how to join
                if not self.is_owner(user) and user.username not in self.contest_eligible:
                    try:
                        self._whisper(
                            user.id,
                            "<#ffffff> 🎫 Mosaba9a: Wsal lv 30 bach trab7 1000g!\n"
                            "<#ffff88> Tip 30g lbot tsjl fmosaba9a! imkn tl3b tawar lv bla tsjil jrb !rank, !stats"
                        )
                    except Exception:
                        pass
                    return
                lb_lines = self.get_leaderboard_text()
                tip_line = "💡 Earn XP: 💬hat|💃dance|🎁tip 10g=+15XP bonus|⏱️stay!"
                if self.is_owner(user):
                    for lb_msg in lb_lines:
                        self._chat(lb_msg)
                        await asyncio.sleep(0.8)
                    await asyncio.sleep(0.5)
                    self._chat(tip_line)
                else:
                    try:
                        for lb_msg in lb_lines:
                            self._whisper(user.id, lb_msg)
                            await asyncio.sleep(0.4)
                        self._whisper(user.id, tip_line)
                    except Exception as e:
                        print(f"[LB whisper] Failed for {user.username}: {e}")
                return

            if low in ('!tiplb', '!tippers'):
                for msg in self.get_tips_leaderboard_text():
                    self._chat(msg)
                    await asyncio.sleep(0.5)
                return

            # ── RANKS & STATS ────────────────────────────────────────
            if low == '!ranks':
                self._chat(
                    "⚡ LEVEL SYSTEM — 50 Levels!\n"
                    "🌱 Lv.1–6   Newcomer → Apprentice\n"
                    "🥉 Lv.7–10  Rookie I–IV\n"
                    "⚔️  Lv.11–14 Fighter I–IV\n"
                    "🗡️  Lv.15–18 Warrior I–IV\n"
                    "🛡️  Lv.19–22 Knight I–IV\n"
                    "🌟 Lv.23–26 Guardian I–IV\n"
                    "💫 Lv.27–30 Elite I–IV\n"
                    "🏆 Lv.31–34 Champion I–IV\n"
                    "👑 Lv.35–38 Master I–IV\n"
                    "💎 Lv.39–42 Grandmaster I–IV\n"
                    "🔥 Lv.43–46 Legend I–IV\n"
                    "⚡ Lv.47–49 Mythic I–III\n"
                    "👹 Lv.50    ★ The Untouchable ★"
                )
                return

            if low.startswith('!rank'):
                parts = msg.split()
                target = parts[1].lstrip('@') if len(parts) > 1 else user.username
                xp     = self.user_ratings.get(target, 0)
                lv     = self.get_level_info(xp)
                vip_status = " 👑 [VIP]" if self.has_vip_access(target) else ""
                # Progress bar (10 blocks)
                if lv['needed'] > 0:
                    filled = int((lv['progress'] / lv['needed']) * 10)
                    bar = "█" * filled + "░" * (10 - filled)
                    prog_str = f"\n<#aaaaaa>[{bar}] {lv['progress']}/{lv['needed']}xp to Lv.{lv['level']+1}"
                else:
                    prog_str = "\n<#ff0000>★ THE UNTOUCHABLE — MAX LEVEL ★"
                self._chat(
                    f"<#{lv['color']}>🏅 @{target}{vip_status}\n"
                    f"{lv['emoji']} Level {lv['level']} — {lv['title']}\n"
                    f"⭐ {xp} total XP"
                    f"{prog_str}"
                )
                return

            if low.startswith('!stats'):
                parts = msg.split()
                target = parts[1].lstrip('@') if len(parts) > 1 else user.username
                pts    = self.user_ratings.get(target, 0)
                lv     = self.get_level_info(pts)
                s      = self.user_stats.get(target, {})

                # Time (live session included)
                total_t = self.user_total_time.get(target, 0)
                now_t   = time.time()
                try:
                    ru = await self.safe_get_room_users()
                    for u2, _ in ru:
                        if u2.username.lower() == target.lower() and u2.id in self.user_join_times:
                            total_t += now_t - self.user_join_times[u2.id]
                            break
                except Exception:
                    pass
                time_str = self.format_time(total_t) if total_t > 0 else "—"

                # Bad word count
                bw_count = sum(
                    v for k, v in self.bad_word_log.get(target, {}).items()
                    if not k.startswith("__")
                )

                msgs_n   = s.get('messages',    0)
                riddles_n= s.get('riddle_wins', 0)
                words_n  = s.get('word_wins',   0)
                spots_n  = s.get('spot_wins',   0)
                visits_n = s.get('visits',      0)
                games_n  = riddles_n + words_n + spots_n
                tips_n   = self.tip_totals.get(target, 0)

                vip_tag  = " 👑VIP" if self.has_vip_access(target) else ""

                # Progress bar (8 blocks)
                if lv['needed'] > 0:
                    filled   = int((lv['progress'] / lv['needed']) * 8)
                    bar      = "█" * filled + "░" * (8 - filled)
                    prog_str = f"[{bar}] {lv['progress']}/{lv['needed']}xp"
                else:
                    bar      = "████████"
                    prog_str = f"[{bar}] ★ MAX ★"

                line1 = f"<#{lv['color']}>📊 @{target}{vip_tag}"
                line2 = f"{lv['emoji']} Lv.{lv['level']} {lv['title']}  ⭐{pts}xp"
                line3 = f"<#aaaaaa>{prog_str}  ⏰{time_str}  🏠{visits_n}"
                line4 = f"<#ffffff>💬{msgs_n}msgs  🎮{games_n}wins  🏆R:{riddles_n} W:{words_n} S:{spots_n}"
                line5 = f"💰{tips_n}g tipped  ⚙️v{bw_count}"

                self._chat(f"{line1}\n{line2}\n{line3}\n{line4}\n{line5}")
                return

            # ── TIME LEADERBOARD ──────────────────────────────────────
            if low in ('!time', '!timelb'):
                # Include current session time for users still in room
                combined = dict(self.user_total_time)
                now = time.time()
                try:
                    room_users = await self.safe_get_room_users()
                    for u, _ in room_users:
                        if u.id in self.user_join_times:
                            live = now - self.user_join_times[u.id]
                            combined[u.username] = combined.get(u.username, 0) + live
                except Exception:
                    pass
                # Exclude bots/owners
                filtered = {u: t for u, t in combined.items() if not self._is_excluded_from_lb(u) and t > 0}
                if not filtered:
                    self._chat("⏰ No time data yet!")
                    return
                sorted_users = sorted(filtered.items(), key=lambda x: x[1], reverse=True)[:10]
                # Time colors per position
                time_colors = {1:"f1c40f", 2:"c0c0c0", 3:"ff8c00", 4:"ff69b4", 5:"bf00ff",
                               6:"00cfff", 7:"00e676", 8:"ff4500", 9:"aaaaaa", 10:"ffffff"}
                # Part 1: ranks 1-5
                lines1 = ["<#f1c40f>⏰ TOP 10 TIME SPENDERS ⏰"]
                for i, (uname, secs) in enumerate(sorted_users[:5], 1):
                    color = time_colors.get(i, "ffffff")
                    lines1.append(f"<#{color}>{self.get_rank_emoji(i)} {uname} — {self.format_time(secs)}")
                self._chat("\n".join(lines1))
                # Part 2: ranks 6-10
                if len(sorted_users) > 5:
                    await asyncio.sleep(0.5)
                    lines2 = ["<#00cfff>⏰ TOP TIME — Part 2/2 ⏰"]
                    for i, (uname, secs) in enumerate(sorted_users[5:], 6):
                        color = time_colors.get(i, "ffffff")
                        lines2.append(f"<#{color}>{self.get_rank_emoji(i)} {uname} — {self.format_time(secs)}")
                    self._chat("\n".join(lines2))
                return

            # ── PLAYER TIME (!tt @user or !tt for self) ───────────────
            if low.startswith('!tt'):
                parts = msg.split()
                target = parts[1].lstrip('@') if len(parts) > 1 else user.username
                total = self.user_total_time.get(target, 0)
                # Add live session if still in room
                now = time.time()
                try:
                    room_users = await self.safe_get_room_users()
                    for u, _ in room_users:
                        if u.username.lower() == target.lower() and u.id in self.user_join_times:
                            total += now - self.user_join_times[u.id]
                            break
                except Exception:
                    pass
                if total == 0:
                    self._chat(f"<#aaaaaa>⏰ No time recorded for @{target} yet!")
                else:
                    self._chat(f"<#00cfff>⏰ @{target} spent {self.format_time(total)} in the room! 🏠")
                return



            # ── SOCIAL ───────────────────────────────────────────────

            if low == '!truth':
                self._chat(f"🤔 TRUTH l @{user.username}: {random.choice(self.truths)}")
                return

            if low == '!dare':
                dare = random.choice(self.dares)
                self._chat(f"😈 DARE l @{user.username}:\n{dare}")
                return

            if low == '!joke':
                if not self.jokes:
                    self._chat("😅 Jokes not loaded — add nokat.json!")
                    return
                joke = random.choice(self.jokes)
                self._chat(joke)
                return

            # ── !R / RI / RII / RIII — RIDDLES (Mixed: Regular + Word Puzzles) ─────
            if low in ('!riddle', '!r', 'ri', 'rii', 'riii', 'riiii', 'riiiii'):
                if not self.riddles and not self.word_puzzles:
                    self._chat("😅 Riddles not loaded!")
                    return

                # ── PERSONAL WHISPER RIDDLE — each player gets their own ──
                now = time.time()

                # Per-user cooldown (10s between requests)
                last = self.user_cooldowns.get(f"riddle_{user.id}", 0)
                if now - last < 10:
                    wait = int(10 - (now - last))
                    try:
                        self._whisper(user.id, f"⏳ Sber {wait}s!")
                    except Exception:
                        pass
                    return
                self.user_cooldowns[f"riddle_{user.id}"] = now

                # Pick a random riddle for THIS player — different from others
                use_word_puzzle = random.random() < 0.5 and self.word_puzzles

                if use_word_puzzle:
                    puzzle, answer = random.choice(self.word_puzzles)
                    riddle_text = f"📝 Complete the word: {puzzle}\n⏳ 3endek 30 sec! Jaweb f chat!"
                    is_word = True
                    variants = []
                else:
                    if not self.riddles:
                        puzzle, answer = random.choice(self.word_puzzles)
                        riddle_text = f"📝 Complete the word: {puzzle}\n⏳ 3endek 30 sec! Jaweb f chat!"
                        is_word = True
                        variants = []
                    else:
                        idx = random.randrange(len(self.riddles))
                        riddle_text = f"🧩 {self.riddles[idx]}\n⏳ 3endek 30 sec! Jaweb f chat!"
                        answer = self.riddle_answers[idx]
                        variants = self.riddle_variants[idx] if idx < len(self.riddle_variants) else []
                        is_word = False

                # Store this player's personal riddle
                if not hasattr(self, '_personal_riddles'):
                    self._personal_riddles = {}
                self._personal_riddles[user.id] = {
                    'answer': answer,
                    'variants': variants,
                    'is_word': is_word,
                    'expires': now + 30,
                }

                # Send riddle via whisper
                try:
                    self._whisper(user.id, riddle_text)
                except Exception as e:
                    print(f"[Riddle] Whisper error: {e}")

                # Auto-expire after 30s if not answered
                async def _expire_personal(uid=user.id, uid_name=user.username, ans=answer):
                    await asyncio.sleep(30)
                    entry = self._personal_riddles.get(uid)
                    if entry and entry['answer'] == ans:
                        self._personal_riddles.pop(uid, None)
                        try:
                            self._whisper(uid, f"⏰ Wa9t sala! Jawab kan: {ans}")
                        except Exception:
                            pass
                asyncio.create_task(_expire_personal())
                return

            # ── !H / لغز — HAJAYAT (Moroccan riddles in Arabic) ────────────
            if low in ('!h', '!hajaya', '!7ajaya', 'لغز'):
                if not self.hajayat:
                    self._chat("😅 حجايات مش محملة — add hajayat.json!")
                    return
                # Global room cooldown — one hajaya at a time
                now = time.time()
                if self.room_hajaya_active:
                    self._chat(f"⏳ @{user.username} — كاين حجاية دابا! جاوب ف chat!")
                    return
                if self.room_riddle_active:  # Don't overlap with riddles
                    self._chat(f"⏳ @{user.username} — كاين riddle دابا! استنى شوية!")
                    return
                if now - self.room_hajaya_last_time < self.room_hajaya_cooldown:
                    wait = int(self.room_hajaya_cooldown - (now - self.room_hajaya_last_time))
                    self._chat(f"⏳ Loading... {wait}s!")
                    return
                idx = random.randrange(len(self.hajayat))
                hajaya = self.hajayat[idx]
                answer = self.hajayat_answers[idx]
                self.room_hajaya_active = True
                self.room_hajaya_answer = answer
                self.room_hajaya_last_time = now
                self._chat(f"🧩 {hajaya}\n⏳ عندكم 20 ثانية!")
                # Auto-reveal after 20 seconds if nobody answered
                async def _reveal_hajaya(ans=answer):
                    await asyncio.sleep(20)
                    if self.room_hajaya_active and self.room_hajaya_answer == ans:
                        self.room_hajaya_active = False
                        self.room_hajaya_answer = None
                        self._chat(f"⏰ الوقت سالا! الجواب: {ans}")
                asyncio.create_task(_reveal_hajaya())
                return

            if low == '!roll':
                self._chat(f"🎲 @{user.username} rolled {random.randint(1, 6)}!")
                return

            if low == '!flip':
                self._chat(f"🪙 @{user.username}: {random.choice(['Heads', 'Tails'])}!")
                return

            # ── STOP (non-owner stops their own emote loop) ───────────
            if low == 'stop' and not self.is_owner(user):
                self._stop_loop(user.id)
                self._chat(f"🛑 @{user.username} stopped.")
                return

            # ── RANDOM EMOTE ──────────────────────────────────────────
            if low == 'random':
                if user.id in self.looping_users:
                    self._chat(f"⚠️ @{user.username} rak deja f loop! Kteb '0' bach twaqaf 🛑")
                    return
                self._chat(f"🎲 @{user.username} random emotes loop! Kteb '0' bach twaqaf 🛑")
                self._start_loop(user.id, self.loop_random_emote(user.id))
                return

            # ── STOP WITH 0 ───────────────────────────────────────────
            if low == '0':
                self._stop_loop(user.id)
                self._chat(f"🛑 @{user.username} stopped!")
                return

            # ── EMOTE NUMBERS ─────────────────────────────────────────
            loop_match   = re.fullmatch(r"loop\s+(\d+)", low)
            number_match = re.fullmatch(r"(\d+)", low)

            if loop_match or number_match:
                is_loop = bool(loop_match)
                index = int(loop_match.group(1) if loop_match else number_match.group(1)) - 1

                if 0 <= index < len(self.emote_keys):
                    emote_name = self.emote_keys[index]
                    emote_data = self.emote_dict[emote_name]
                    emote_id   = emote_data[0]
                    duration   = float(emote_data[1])

                    if emote_id in self.paid_emotes:
                        return  # silently skip paid emotes
                    if is_loop:
                        if user.id in self.looping_users:
                            self._chat(
                                f"⚠️ @{user.username} rak deja f loop! Kteb 'stop' awwel, men b3d kteb loop jdid 🛑"
                            )
                            return
                        self._chat(f"🔄 @{user.username} looping #{index + 1}")
                        self.user_loop_emotes[user.id] = (emote_id, duration)
                        self._start_loop(user.id, self.loop_emote(user.id, emote_id, duration))
                    else:
                        try:
                            await self.highrise.send_emote(emote_id, user.id)
                        except Exception as _ee:
                            if "not free" in str(_ee).lower() or "not owned" in str(_ee).lower():
                                self._record_paid_emote(emote_id)
                else:
                    self._chat(f"❌ Invalid. Choose 1-{len(self.emote_keys)}")
                return

            # ── EMOTE BY NAME ─────────────────────────────────────────
            # Supports: "dab" → play once | "loop dab" → loop
            name_loop_match = re.fullmatch(r"loop\s+(.+)", low)
            is_name_loop    = bool(name_loop_match)
            emote_query     = name_loop_match.group(1).strip() if is_name_loop else low.strip()

            # Build lowercase lookup map — also build a no-spaces version for one-word matching
            emote_lower_map   = self._emote_lower_map
            emote_nospace_map = self._emote_nospace_map

            # 1) Exact match (case-insensitive)
            matched_key = emote_lower_map.get(emote_query)

            # 1b) No-space match (e.g. "laidback" → "Laid Back", "ghostfloat" → "Ghost Float")
            if not matched_key:
                matched_key = emote_nospace_map.get(emote_query.replace(" ", ""))

            # No partial/fuzzy matching — exact only to avoid false triggers

            if matched_key:
                emote_data = self.emote_dict[matched_key]
                emote_id   = emote_data[0]
                duration   = float(emote_data[1])

                if emote_id in self.paid_emotes:
                    return  # silently skip paid emotes
                if is_name_loop:
                    if user.id in self.looping_users:
                        self._chat(
                            f"⚠️ @{user.username} rak deja f loop! Kteb 'stop' awwel 🛑"
                        )
                        return
                    self._chat(f"🔄 @{user.username} looping {matched_key}")
                    self._start_loop(user.id, self.loop_emote(user.id, emote_id, duration))
                else:
                    try:
                        await self.highrise.send_emote(emote_id, user.id)
                    except Exception as _ee:
                        if "not free" in str(_ee).lower() or "not owned" in str(_ee).lower():
                            self._record_paid_emote(emote_id)
                return

        except Exception as e:
            log_crash("on_chat", e, f"msg={message[:80]}")
            print(f"Error in on_chat: {e}")

    # Emotes that have a landing/standing-up animation at end — cut early to hide it
    FLOAT_EMOTES = {
        "emote-ghost-idle",   # Ghost Float   19.57s — land ~4.5s
        "emote-float",        # Float          8.99s — land ~1.5s
        "idle-floating",      # Fairy Float         — land ~1.5s
        "emote-gravity",      # Gravity        8.96s — land ~1.5s
        "emote-telekinesis",  # Telekinesis   10.49s — land ~1.5s
        "emote-astronaut",    # Astronaut     13.79s — land ~1.5s
    }

    # Per-emote override — hardcoded sleep times for smooth looping
    # FLOAT_CUT is now only a fallback; primary timing is in LOOP_INTERVAL_OVERRIDE
    FLOAT_CUT = {
        "emote-ghost-idle": 5.07,
        "emote-float":      1.5,
        "idle-floating":    1.5,
        "emote-gravity":    1.5,
        "emote-telekinesis":1.5,
        "emote-astronaut":  1.5,
    }

    # ── POSE-MATCH LOOP INTERVALS ─────────────────────────────────────────────
    # Root cause of all emote twitching: send_emote resets to frame 0 (entry pose).
    # Fix: restart at the animation frame whose pose best matches frame 0,
    # making the reset invisible. Timings = TOTAL cycle from send_emote call-time.
    # loop_emote() subtracts network latency via time.monotonic() automatically.
    #
    # FLOAT emotes   → restart at ~58-62% = peak-hover matches frame-0 rising pose
    # SIT/LAY emotes → restart just before get-up tail at settled-but-close-to-entry pose
    # LONG IDLES     → restart at ~70-73% = stable pose closest to frame-0 entry pose
    # TRUE LOOPS     → NOT here — handled by _emote_sleep with duration+0.05
    # SHORT ONE-SHOTS→ NOT here — handled by _emote_sleep with duration-0.2
    # LOOP_INTERVAL_OVERRIDE is intentionally empty.
    # 
    # THE CORRECT APPROACH (confirmed from Highrise official emote data):
    # ─────────────────────────────────────────────────────────────────────
    # Do NOT restart mid-animation. Let the emote play almost to its full
    # natural duration, then fire the next send_emote right before the very
    # last frames of the exit animation. The client blends the tail of the
    # current play with the start of the new play — this is what makes it
    # look smooth. This works because:
    #   - The exit pose (last ~0.1s) is close to the entry pose (frame 0)
    #   - The client interpolates between them naturally
    #   - No jarring mid-animation jump happens
    #
    # The _emote_sleep() function already implements this correctly using
    # duration - 0.1s for idles and duration - 0.2s for one-shots.
    # The monotonic timing fix ensures network latency doesn't drift the cycle.
    #
    # TRUE_LOOP_EMOTES (idle-loop-*, idle-dance-*, idle-floating) are sent
    # ONCE and loop forever on the server — they never need re-sending.
    LOOP_INTERVAL_OVERRIDE = {
        "idle-floating": 13.5,  # Fairy Float 15.0s — re-send at 13.5s (1.5s tail)
    }
    # Emotes with sit/lay get-up animation at end
    GETUP_EMOTES = {
        "sit-relaxed", "sit-open", "sit-idle-cute", "sit-idle-phone-text",
        "idle-loop-sitfloor", "idle-floorsleeping", "idle-floorsleeping2",
        "idle_layingdown", "idle_layingdown2", "idle-crouched",
        "idle-laying-phone-texting", "idle-laying-phone-talking",
        "emote-fainting",
    }

    # ── TRUE SERVER-SIDE LOOPING EMOTES ──────────────────────────────────────
    # These loop NATIVELY on the Highrise server forever after one send_emote.
    # The bot sends them ONCE, then sleeps for a very long keepalive interval.
    # Re-sending them causes the visible snap — so we intentionally avoid it.
    # All other emotes are one-shots and WILL snap on every restart — that is
    # a hard Highrise client limitation, not a timing problem.
    TRUE_LOOP_EMOTES = {
        "idle-loop-sitfloor", "idle-loop-tired", "idle-loop-tapdance",
        "idle-loop-shy",      "idle-loop-sad",   "idle-loop-happy",
        "idle-loop-annoyed",  "idle-loop-aerobics",
        "idle-dance-casual",  "idle-dance-tiktok4",  "idle-dance-tiktok7",
        "idle-dance-headbobbing", "idle-dance-swinging",
        # idle-floating removed — re-sent manually for reliability
    }

    # ── EXIT TAIL LENGTHS ────────────────────────────────────────────────────
    # Every one-shot emote ends with an exit tail — landing, standing up,
    # or returning to neutral. The duration in emotes.py includes this tail.
    #
    # Strategy: fire the next send_emote at the EXACT moment the tail starts.
    # Frame 0 of the emote (entry pose) is close to the pose at tail-start,
    # so the client transition is nearly invisible.
    #
    # Additionally, the bot pre-compensates ~0.15s for WebSocket round-trip
    # (server → client latency) so the new play arrives frame-perfect.
    #
    # Ghost Float (19.57s): landing starts ~14.5s. Frame 0 = arms-up rising.
    # Landing pose = arms-up descending. Very close match → tiny snap.
    #
    # Sit/lay (e.g. 24.58s): get-up starts ~23.1s. Frame 0 = lying down.
    # Fire just before get-up → avatar seamlessly re-lies down.
    EMOTE_EXIT_TAIL = {
        # ── Float / hover ─────────────────────────────────────────────────────
        # sit-open (1.5s tail) confirmed WORKING as reference.
        # Ghost float: "stands then floats" = landing plays THEN frame0 rises.
        # Landing must start earlier than 5.0s — increase tail until stand disappears.
        "emote-ghost-idle":   6.5,    # 19.57s — sleep 12.92s (was 5.0, still stood → increase)
        "emote-float":        2.0,    # 9.00s  — sleep 6.85s
        "emote-gravity":      2.0,    # 8.96s  — sleep 6.81s
        "emote-telekinesis":  2.0,    # 10.49s — sleep 8.34s
        "emote-astronaut":    2.5,    # 13.79s — sleep 11.14s
        "emote-jetpack":      2.5,    # 16.76s — sleep 14.11s
        "emote-wings":        2.0,    # 13.13s — sleep 10.98s
        "hcc-jetpack":        2.0,    # 10.00s — sleep 7.85s
        # ── Sit / lay: fire just before get-up starts ─────────────────────────
        # sit-open CONFIRMED WORKING at 1.5s tail — use as baseline.
        # Floor emotes: "stands then goes down" = stand-up plays THEN frame0 entry.
        # get-up tail is longer for floor emotes (avatar must rise from ground).
        "sit-relaxed":        1.5,    # 29.89s — CONFIRMED OK same as sit-open
        "sit-open":           1.5,    # 20.00s — CONFIRMED WORKING ✓
        "sit-idle-cute":      1.5,    # 20.00s (paid)
        "sit-idle-phone-text":1.5,    # 20.00s (paid)
        "idle-floorsleeping": 2.8,    # 13.94s — sleep 10.99s (was 1.5, stood → increase)
        "idle-floorsleeping2":2.8,    # 17.25s — sleep 14.30s
        "idle_layingdown":    2.8,    # 24.58s — sleep 21.63s
        "idle_layingdown2":   2.8,    # 15.00s — sleep 12.05s
        "idle-laying-phone-texting": 2.5,   # 15.00s — sleep 12.35s
        "idle-laying-phone-talking":  2.5,  # 15.00s — sleep 12.35s
        "idle-crouched":      1.8,    # 15.00s — sleep 13.05s
        "idle-phone-camera":  1.5,    # 15.00s — sleep 13.35s
        "idle-phone-talking":  1.5,   # 15.00s — sleep 13.35s
        "emote-fainting":     2.8,    # 18.42s — sleep 15.47s (falls to floor, long get-up)
        # ── Long standing idles ───────────────────────────────────────────────
        # These return to neutral pose at the end — frame 0 ≈ neutral.
        # Fire right at tail start for minimal gap.
        "idle_zombie":        0.5,    # 28.75s
        "idle-sad":           0.5,    # 24.38s
        "idle-posh":          0.5,    # 21.85s
        "idle-angry":         0.5,    # 25.43s
        "idle-enthusiastic":  0.5,    # 15.94s
        "idle-hero":          0.5,    # 21.88s
        "idle-lookup":        0.5,    # 22.34s
        "idle-fighter":       0.5,    # 15.00s
        "idle-sleep":         0.5,    # 15.00s
        "idle-wild":          0.5,    # 26.42s
        "idle-nervous":       0.5,    # 21.71s
        "idle-toilet":        0.5,    # 32.17s
        "idle-uwu":           0.5,    # 24.76s
        "idle-guitar":        0.5,    # 13.23s
        "idle_singing":       0.5,    # 10.26s
        # ── Frog: has a sit-down landing tail ─────────────────────────────────
        "emote-frog":         1.5,    # 14.55s — sleep 13.05s
        # ── Bunny Hop: landing tail ────────────────────────────────────────────
        "emote-bunnyhop":     0.8,    # 12.38s
        # ── Harlem Shake: ends with a stand-up ────────────────────────────────
        "emote-harlemshake":  0.5,    # 13.56s
        # ── Tap Dance: ends cleanly ────────────────────────────────────────────
        "emote-tapdance":     0.4,    # 11.06s
        # ── Headball / Sumo: action then stand ────────────────────────────────
        "emote-headball":     0.5,    # 10.07s
        "emote-sumo":         0.5,    # 10.87s
    }

    # Network pre-compensation: fire this many seconds BEFORE the tail starts
    # to account for WebSocket round-trip (bot → server → client ≈ 100-300ms).
    # 0.15s = conservative middle estimate. Keeps frame 0 arriving on time.
    EMOTE_LATENCY_COMP = 0.15

    def _emote_sleep(self, emote_id: str, duration: float) -> float:
        """Return how long to sleep (from send_emote call-time) before re-sending.

        Firing strategy:
          sleep = (duration - tail) - latency_comp
          
        This fires send_emote slightly BEFORE the tail starts, so by the time
        the server processes and pushes to the client, the new frame 0 arrives
        exactly as the tail would have begun. Result: nearly invisible snap.

        TRUE_LOOP_EMOTES never reach this — they are sent once and loop forever.
        
        Dance emotes: Play FULL duration without cutting tail for smooth loops.
        """
        if emote_id in self.TRUE_LOOP_EMOTES:
            return duration + 0.05  # safety fallback only

        # Dance emotes should play FULL animation - no tail cutting
        if emote_id.startswith("dance-"):
            return duration  # Full duration for dance emotes
        
        tail = self.EMOTE_EXIT_TAIL.get(emote_id, 0.2)
        raw = duration - tail - self.EMOTE_LATENCY_COMP
        return max(raw, 0.5)

    FLOOR_EMOTES = {
        # Laying / sleeping
        "idle-floorsleeping",       # Cozy Nap
        "idle-floorsleeping2",      # Relaxing
        "idle_layingdown",          # Attentive
        "idle_layingdown2",         # Relaxed
        # Sitting
        "sit-relaxed",              # Repose
        "sit-open",                 # Laid Back
        "sit-idle-cute",            # Rest
        "sit-idle-phone-text",      # Rest And Text
        "idle-loop-sitfloor",       # Sit
        # Looping idles
        "idle-loop-tired",          # Sleepy
        "idle-loop-tapdance",       # Tap Loop
        "idle-loop-shy",            # Shy Loop
        "idle-loop-sad",            # Bummed
        "idle-loop-happy",          # Chillin'
        "idle-loop-annoyed",        # Annoyed
        "idle-loop-aerobics",       # Aerobics
        # Standing idles
        "idle_zombie",              # Zombie
        "idle-sad",                 # Pouty Face
        "idle-posh",                # Posh
        "idle-nervous",             # Nervous
        "idle-toilet",              # Toilet
        "idle-wild",                # Scritchy
        "idle-uwu",                 # Uwu
        "idle-guitar",              # Air Guitar
        "idle_singing",             # Singing
        "idle-sleep",               # Idle Sleep
        "idle-fighter",             # Fighter Idle
        "idle-angry",               # Irritated
        "idle-enthusiastic",        # Enthused
        "idle-hero",                # Hero Pose
        "idle-lookup",              # Ponder
        # Dance idles
        "idle-dance-casual",        # Casual Dance
        "idle-dance-tiktok4",       # Tiktok Dance 4
        "idle-dance-tiktok7",       # Tiktok 7
        "idle-dance-headbobbing",   # Feel The Beat
        "idle-dance-swinging",      # Boogie Swing
        # Float / hover — MUST cut early to hide stand-up animation
        "emote-ghost-idle",         # Ghost Float
        "emote-float",              # Float
        "idle-floating",            # Fairy Float
        "emote-gravity",            # Gravity
        "emote-fainting",           # Faint
        "emote-stargaze",           # Star Gazing
        # Phone / crouched idles
        "idle-phone-camera",        # Selfie Time
        "idle-phone-talking",       # Phone Talking
        "idle-laying-phone-texting",# Infinite Scroll
        "idle-laying-phone-talking",# Yap Attack
        "idle-crouched",            # Crouched
    }

    async def bot_emote_loop(self, emote_id: str, duration: float):
        """Loop ONE specific emote for the bot itself (set via !botemote N)."""
        try:
            while True:
                if not self.is_connected:
                    await asyncio.sleep(2)
                    continue
                # Check owner hasn't changed the emote
                if self.bot_emote_id != emote_id:
                    break
                call_time = time.monotonic()
                if emote_id in self.TRUE_LOOP_EMOTES:
                    try:
                        await self.highrise.send_emote(emote_id)
                    except Exception as e:
                        err_str = str(e).lower()
                        if "not free" in err_str or "not owned" in err_str:
                            self._record_paid_emote(emote_id)
                            break
                        if "not in room" in err_str:
                            await asyncio.sleep(5)   # not loaded yet — retry
                            continue
                        break
                    # Server loops it — just keepalive
                    while self.bot_emote_id == emote_id:
                        await asyncio.sleep(30)
                    break
                else:
                    try:
                        await self.highrise.send_emote(emote_id)
                    except Exception as e:
                        err_str = str(e).lower()
                        if "not free" in err_str or "not owned" in err_str:
                            self._record_paid_emote(emote_id)
                            break
                        if "not in room" in err_str:
                            await asyncio.sleep(5)   # not loaded yet — retry
                            continue
                        break
                    target_cycle = self._emote_sleep(emote_id, duration)
                    elapsed = time.monotonic() - call_time
                    sleep_time = max(max(target_cycle, 3.0) - elapsed, 0.05)  # min 3s cycle for bot emote
                    await asyncio.sleep(sleep_time)
        except asyncio.CancelledError:
            pass
        except Exception as e:
            log_crash("bot_emote_loop", e)
            print(f"[BotEmote] Error: {e}")

    async def auto_lb_loop(self):
        """Disabled — leaderboard only shown when players type !lb."""
        while True:
            await asyncio.sleep(3600)  # sleep forever, never broadcasts

    # ─────────────────────────────────────────────────────────────────
    #  DAWYA WORD GAME
    # ─────────────────────────────────────────────────────────────────
    # ─────────────────────────────────────────────────────────────────────────
    # SINGLE GAME SCHEDULER — replaces 4 separate competing loops
    # ─────────────────────────────────────────────────────────────────────────
    # Root cause of hammering: each old loop slept independently then all woke
    # up and checked auto_game_active in the same asyncio tick — a race condition
    # that let multiple games fire at once.
    #
    # Fix: ONE loop picks ONE game at a time, plays it to completion, waits a
    # cooldown, then picks the next. auto_game_active is set for the entire
    # duration of the game including the cooldown, so nothing else can sneak in.
    # ─────────────────────────────────────────────────────────────────────────

    async def _run_trap_game(self):
        """Trap game — players pick 1-11, 3 are bombs. Survivors win +3 XP."""
        # Need at least 2 players
        room_users = await self.safe_get_room_users()
        real_users = [u for u, _ in room_users if u.id != self.highrise.my_id]
        if len(real_users) < 2:
            self.trap_active = False
            return

        self.trap_active = True
        self.trap_picks  = {}
        self.trap_bombs  = set()

        grid = "🟨🟨🟨🟨🟩🟩🟩🟦🟦🟦🟦"
        self._chat(
            f"🎰 TRAP GAME!\n"
            f"{grid}\n"
            f"💣 3 numbers hide a BOMB!\n"
            f"🔢 khtar ra9m 1 mn 1-11!\n"
            f"⏳ 20 seconds... choose wisely! 😈"
        )

        await asyncio.sleep(20)
        self.trap_active = False

        if not self.trap_picks:
            self._chat("⏰ Nobody picked! Cowards! 😅")
            return

        # Pick 3 random bomb numbers from 1-11
        all_nums = list(range(1, 12))
        self.trap_bombs = set(random.sample(all_nums, 3))

        # Build result grid
        num_emojis = ["1️⃣","2️⃣","3️⃣","4️⃣","5️⃣","6️⃣","7️⃣","8️⃣","9️⃣","🔟","1️⃣1️⃣"]
        grid_result = ""
        for i, n in enumerate(range(1, 12)):
            grid_result += f"{num_emojis[i]}{'💣' if n in self.trap_bombs else '✅'} "
            if i == 5:
                grid_result += "\n"

        # Categorize players
        bombed  = [u for u, n in self.trap_picks.items() if n in self.trap_bombs]
        safe    = [u for u, n in self.trap_picks.items() if n not in self.trap_bombs]

        result_lines = [f"⏰ Time's up! Results:\n{grid_result}"]

        if bombed:
            # FIX: cap names to avoid message explosion with 120 players.
            shown = " ".join(f"@{u}" for u in bombed[:10])
            extra = f" +{len(bombed)-10} more" if len(bombed) > 10 else ""
            result_lines.append(f"💣 {shown}{extra} picked a BOMB! 😵")

        if safe:
            shown = " ".join(f"@{u}" for u in safe[:10])
            extra = f" +{len(safe)-10} more" if len(safe) > 10 else ""
            result_lines.append(f"🏆 Survivors: {shown}{extra} +3 XP each! 🎉")
            for uname in safe:
                self.add_rating_points(uname, 3)
            self._persist()
        else:
            result_lines.append("💀 Everyone hit a BOMB! DARK LORD wins! 😈")

        self._chat("\n".join(result_lines))
        self.trap_bombs = set()
        self.trap_picks = {}

    async def _run_numguess(self):
        """Run one round of number guess. Returns when round is over.
        Only ONE number is picked. First correct guesser wins 10g + 1pt."""
        number = random.randint(1, 7)
        self.numguess_answer  = number
        self.numguess_active  = True
        self.numguess_winners = []
        self.numguess_guessed = set()  # Clear who guessed - fresh game!
        header = self.gradient_text("🔢 GUESS THE NUMBER! 🔢", "cyan")
        self._chat(
            f"{header}\n"
            f"🎯 Khtar 1 Ra9m m 1 L 7!\n"
            f"⏳ 20 secondes — Li lgah irba7 10g! 💰🏆"
        )
        await asyncio.sleep(20)
        self.numguess_active = False
        ans = self.numguess_answer
        self.numguess_answer = None
        winners = list(self.numguess_winners)
        self.numguess_winners = []
        if winners:
            winner_name = winners[0]  # only first correct guesser wins
            # Winner was already announced and paid immediately in on_chat
            # Only announce here if somehow missed (edge case)
            pass
        else:
            self._chat(f"⏰ Nobody guessed it! The number was {ans} 😅")

    async def _pay_numguess_winner(self, winner_name: str):
        """Tip the numguess winner 10g. Retries if wallet is low."""
        gold_bar = self.to_gold_bar(10)
        if not gold_bar:
            self._chat("⚠️ 10g tip failed — invalid amount!")
            return
        # Find winner's user ID from room cache
        winner_id = None
        for u, _ in self._room_cache:
            if u.username == winner_name:
                winner_id = u.id
                break
        if not winner_id:
            self._chat(f"⚠️ Couldn't find @{winner_name} to tip — pay manually!")
            return
        for attempt in range(5):
            try:
                balance = await self.get_wallet_gold()
                if balance >= 10:
                    await self.highrise.tip_user(winner_id, gold_bar)
                    self._chat(f"💰 @{winner_name} received 10g! Mabrook! 🎉")
                    return
                else:
                    print(f"[NumGuess] Wallet {balance}g < 10g — retry {attempt+1}/5 in 60s")
                    await asyncio.sleep(60)
            except Exception as e:
                log_crash("_pay_numguess_winner", e)
                print(f"[NumGuess] Tip error: {e}")
                await asyncio.sleep(30)
        self._chat(f"⚠️ Couldn't tip @{winner_name} 10g — wallet empty. Pay manually!")

    async def _run_dawya(self):
        """Run one round of dawya. Returns when round is over."""
        word = random.choice(self.dawya_words)
        self.dawya_current_word = word
        self.dawya_active  = True
        self.dawya_claimed = False
        announce = self.gradient_text("⚡ Dawya CHALLENGE! ⚡", "fire")
        self._chat(
            f"{announce}\n"
            f"🏃 Ktb bzrba->'{word}' f chat "
            f"lwl +3 n9at f LB🏆"
        )
        await asyncio.sleep(20)
        if self.dawya_active and not self.dawya_claimed:
            self.dawya_active = False
            self.dawya_current_word = None
            self._chat(f"⏰ Wa9t sala! Ma7ad kteb '{word}'... 😅")
        self.dawya_active = False
        self.dawya_current_word = None

    async def auto_game_scheduler(self):
        """Single scheduler — runs ONE game at a time, never hammers the chat.

        Replaces the 4 separate game loops that used to compete in a race
        condition. This loop owns auto_game_active for the entire duration of
        each game + cooldown, so no two games ever overlap.

        Schedule:
          • Wait 120s before first game
          • Pick a random game from the rotation
          • Run it (20-30s)
          • Wait cooldown (90-180s) before next game
        """
        # Stagger: 4 separate loops used to all start at different offsets.
        # We wait 120s then run continuously with inter-game cooldowns.
        await asyncio.sleep(120)
        # Weighted rotation — boss appears once every 7 games
        game_rotation = ["numguess", "dawya", "trap", "tap",
                         "numguess", "dawya", "boss"]
        idx = 0
        while True:
            try:
                if not self.is_connected:
                    await asyncio.sleep(5)
                    continue

                # ── pick next game ────────────────────────────────────────────
                game = game_rotation[idx % len(game_rotation)]
                idx += 1

                # ── lock ─────────────────────────────────────────────────────
                self.auto_game_active = True
                try:
                    if game == "numguess":
                        await self._run_numguess()
                    elif game == "dawya":
                        await self._run_dawya()
                    elif game == "tap":
                        valid = [s for s in self.tap_game_spots if s is not None]
                        if len(valid) >= 1:
                            self.tap_game_active = True
                            await self.run_tap_game()
                        # else skip silently — no spots configured
                    elif game == "boss":
                        await self._run_boss_fight()
                    elif game == "trap":
                        await self._run_trap_game()
                except Exception as e:
                    err = str(e).lower()
                    if "closing transport" in err or "not connected" in err:
                        # reset all game flags — do NOT set is_connected here;
                        # only on_disconnect() is authoritative for that flag
                        self.numguess_active = False; self.numguess_answer = None
                        self.dawya_active    = False; self.dawya_current_word = None
                        self.boss_active     = False
                        self.trap_active     = False
                    else:
                        log_crash(f"auto_game_scheduler/{game}", e)
                        print(f"[GameScheduler] Error in {game}: {e}")
                finally:
                    # Always release lock, even on error
                    self.auto_game_active = False

                # ── cooldown between games (90-180s) ─────────────────────────
                cooldown = random.randint(90, 180)
                await asyncio.sleep(cooldown)

            except asyncio.CancelledError:
                return
            except Exception as e:
                log_crash("auto_game_scheduler", e)
                print(f"[GameScheduler] Outer error: {e}")
                await asyncio.sleep(30)

    # ── kept as no-ops so existing on_start() create_task calls don't crash ──
    async def numguess_game_loop(self):
        """Deprecated — replaced by auto_game_scheduler."""
        pass

    async def dawya_game_loop(self):
        """Deprecated — replaced by auto_game_scheduler."""
        pass

    async def run_tap_game(self):
        """Run the tap game — ONE random spot per round, first player to reach it wins 10 pts, game over.
        Next auto-round will pick a different random spot number."""
        try:
            valid_spots = [s for s in self.tap_game_spots if s is not None]
            total = len(valid_spots)
            if total < 1:
                self._chat("❌ Ma3ndnach spots! Sett !settap 1 awwel.")
                self.tap_game_active = False
                return

            # Pick ONE random spot index for this entire round
            spot_idx = random.randrange(total)
            tx, ty, tz = valid_spots[spot_idx]
            spot_num = spot_idx + 1  # display number (1-based)

            header = self.gradient_text("🎯 TAP GAME! 🎯", "fire")
            self._chat(
                f"{header}\n"
                f" Sir l ra9m {spot_num}!\n"
                f"🏆 Lwl wa7ed yosal → +10 pts w game over! ⏱️ 15 sec!"
            )
            await asyncio.sleep(5)  # grace period before checking starts

            winner = None
            deadline = time.time() + 10  # 10s detection window after grace

            while time.time() < deadline and self.tap_game_active:
                await asyncio.sleep(0.8)
                try:
                    room_users = self._room_cache
                    for u, pos in room_users:
                        if u.id == self.highrise.my_id:
                            continue
                        if not hasattr(pos, "x"):
                            continue
                        dist = ((pos.x - tx) ** 2 + (pos.z - tz) ** 2) ** 0.5
                        if dist <= self.tap_game_radius:
                            winner = u
                            break
                    if winner:
                        break
                except Exception as e:
                    print(f"[TapGame] Check error: {e}")

            if not self.tap_game_active:
                return

            if winner:
                self.add_rating_points(winner.username, 10)
                self._stat(winner.username, 'spot_wins')
                win_txt = self.gradient_text(f"🏆 @{winner.username} WON SPOT {spot_num}!", "gold")
                self._chat(f"{win_txt} +10 pts! 🎉 Game over!")
                try:
                    await self.highrise.react("clap", winner.id)
                    await asyncio.sleep(0.2)
                    try:
                        await self.highrise.react("heart", winner.id)
                    except Exception:
                        pass
                except Exception:
                    pass
                self._persist()
            else:
                self._chat(f"⏰ Ma7ad wsal l Spot {spot_num}! Ma7ad rbe7 😅")

        except asyncio.CancelledError:
            pass
        except Exception as e:
            err = str(e).lower()
            if "closing transport" in err or "not connected" in err:
                pass  # do NOT set is_connected here; only on_disconnect() is authoritative
            else:
                log_crash("run_tap_game", e)
                print(f"[TapGame] Error: {e}")
        finally:
            self.tap_game_active = False
            self.tap_game_task = None

    async def auto_tap_game_loop(self):
        """Deprecated — tap game is now part of auto_game_scheduler queue to prevent overlap."""
        pass


    async def on_disconnect(self) -> None:
        """Called by SDK when WebSocket drops.
        DO NOT set is_connected=True here — on_start() does that when SDK reconnects.
        Setting it True here causes API calls into a dead socket."""
        self.is_connected = False
        self._room_cache = []

        # Instantly wipe any queued chat messages accumulated during the outage.
        # Without this, the bot reconnects but spends 30-150s draining stale greetings
        # before it can respond to anything new — it looks online but ignores everyone.
        drained = 0
        while not self._chat_queue.empty():
            try:
                self._chat_queue.get_nowait()
                self._chat_queue.task_done()
                drained += 1
            except Exception:
                break
        if drained:
            print(f"[DISCONNECT] Cleared {drained} stale queued messages.")

        # Also drain stale whispers — after reconnect players no longer need
        # riddle replies or expired-answer messages from the old session.
        w_drained = 0
        while not self._whisper_queue.empty():
            try:
                self._whisper_queue.get_nowait()
                self._whisper_queue.task_done()
                w_drained += 1
            except Exception:
                break
        if w_drained:
            print(f"[DISCONNECT] Cleared {w_drained} stale queued whispers.")
        self.looping_users.clear()
        # Cancel all active loop tasks cleanly
        for task in list(self._loop_tasks.values()):
            if task and not task.done():
                task.cancel()
        self._loop_tasks.clear()
        self._loop_notinroom_count.clear()
        self.users_dancing_on_floor.clear()
        self._floor_beat_errors.clear()
        self.vip_warned.clear()
        # join_points_given intentionally NOT cleared — it's persisted to disk
        # so users don't get the first-join +5 XP bonus on every reconnect.
        # Clear stale join times so session time doesn't inflate on reconnect
        self.user_join_times.clear()
        # Cancel follow loop if active
        if hasattr(self, '_follow_task') and self._follow_task and not self._follow_task.done():
            self._follow_task.cancel()
        self._follow_task = None
        self.following_user = None
        self.following_username = None
        self._follow_task = None
        print("[DISCONNECT] Bot disconnected — waiting for SDK to reconnect...")

    def _start_loop(self, user_id, coro):
        """Cancel any existing loop for this user, start new one atomically."""
        old_task = self._loop_tasks.get(user_id)
        if old_task and not old_task.done():
            old_task.cancel()
        self.looping_users[user_id] = True
        task = asyncio.create_task(coro)
        self._loop_tasks[user_id] = task
        return task

    def _stop_loop(self, user_id):
        """Stop loop for this user cleanly."""
        self.looping_users.pop(user_id, None)
        task = self._loop_tasks.pop(user_id, None)
        if task and not task.done():
            task.cancel()

    async def _delayed_loop_restore(self):
        """After reconnect: wait 30s for room cache to refresh, then restore emote loops.
        This prevents 'Target user not in room' spam caused by stale cache on reconnect."""
        await asyncio.sleep(30)
        if not self.is_connected:
            return
        room_ids = {u.id for u, _ in self._room_cache}
        restored = 0
        for uid, (eid, dur) in list(self.user_loop_emotes.items()):
            if uid in room_ids and uid not in self.looping_users:
                self._start_loop(uid, self.loop_emote(uid, eid, dur))
                restored += 1
            else:
                self.user_loop_emotes.pop(uid, None)
        if restored:
            print(f"[Reconnect] Restored {restored} emote loop(s) from fresh cache")
        else:
            print(f"[Reconnect] No active emote loops to restore")

    async def loop_emote(self, user_id, emote_id, duration):
        current_task = asyncio.current_task()
        try:
            while True:
                if not self.looping_users.get(user_id, False):
                    break
                if self._loop_tasks.get(user_id) is not current_task:
                    break
                if not self.is_connected:
                    await asyncio.sleep(2)
                    continue
                # ── KEY FIX: record call time BEFORE awaiting send_emote ──────
                # The Highrise WebSocket round-trip for send_emote takes ~100–300ms.
                # If we sleep AFTER the await returns, that latency already eats
                # into our timing window — causing Ghost Float (and other
                # non-looping emotes) to briefly show their stand-up / relaxed-
                # stand animation before being re-sent.  Measuring wall-clock time
                # from the *call* moment and subtracting the await cost gives us
                # the correct remaining sleep, keeping the emote seamless.
                call_time = time.monotonic()
                if emote_id in self.TRUE_LOOP_EMOTES:
                    # ── TRUE SERVER-SIDE LOOP ──────────────────────────────
                    # Send ONCE. The Highrise server loops it forever.
                    # Re-sending causes the snap — so we just sleep and check
                    # the loop is still active. No re-send needed.
                    try:
                        await self.highrise.send_emote(emote_id, user_id)
                        self._loop_notinroom_count.pop(user_id, None)  # Reset on success
                    except Exception as e:
                        err_str = str(e).lower()
                        if "not free" in err_str or "not owned" in err_str:
                            self._record_paid_emote(emote_id)
                            self._chat("❌ That emote is paid — recorded for removal!")
                            self._loop_notinroom_count.pop(user_id, None)
                            self._stop_loop(user_id)
                            break
                        elif "not in room" in err_str or "target user" in err_str:
                            count = self._loop_notinroom_count.get(user_id, 0) + 1
                            self._loop_notinroom_count[user_id] = count
                            if count >= 5:
                                # User genuinely gone — clean up completely
                                print(f"[Loop] {user_id} not in room x5 — stopping loop")
                                self._loop_notinroom_count.pop(user_id, None)
                                self.user_loop_emotes.pop(user_id, None)
                                self._stop_loop(user_id)
                                break
                            print(f"[Loop] Transient error for {user_id} ({count}/5): {e}")
                            await asyncio.sleep(3)
                            continue
                        else:
                            print(f"[Loop] Emote error for {user_id}: {e}")
                            self._stop_loop(user_id)
                            break
                    # Just keepalive — check every 30s that the loop is still wanted
                    while self.looping_users.get(user_id, False) and self._loop_tasks.get(user_id) is current_task:
                        await asyncio.sleep(30)
                    # Only break if user stopped intentionally
                    if not self.looping_users.get(user_id, False):
                        break
                else:
                    # ── ONE-SHOT EMOTE — must re-send to keep playing ──────
                    # Note: every re-send causes a 1-2 frame snap at frame 0.
                    # This is a hard Highrise client limit — cannot be avoided.
                    # The timing below minimises the snap by restarting as close
                    # to a pose-matched frame as possible.
                    try:
                        await self.highrise.send_emote(emote_id, user_id)
                        self._loop_notinroom_count.pop(user_id, None)  # Reset on success
                    except Exception as e:
                        err_str = str(e).lower()
                        if "not free" in err_str or "not owned" in err_str:
                            self._record_paid_emote(emote_id)
                            self._chat("❌ That emote is paid — recorded for removal!")
                            print(f"[PaidEmotes] Loop detected paid emote: {emote_id} | error: {e}")
                            self._loop_notinroom_count.pop(user_id, None)
                            self._stop_loop(user_id)
                            break
                        elif "not in room" in err_str or "target user" in err_str:
                            count = self._loop_notinroom_count.get(user_id, 0) + 1
                            self._loop_notinroom_count[user_id] = count
                            if count >= 5:
                                # User genuinely gone — clean up completely
                                print(f"[Loop] {user_id} not in room x5 — stopping loop")
                                self._loop_notinroom_count.pop(user_id, None)
                                self.user_loop_emotes.pop(user_id, None)
                                self._stop_loop(user_id)
                                break
                            print(f"[Loop] Transient error for {user_id} ({count}/5): {e}")
                            await asyncio.sleep(3)
                            continue
                        else:
                            print(f"[Loop] Emote error for {user_id}: {e}")
                            self._stop_loop(user_id)
                            break
                    if emote_id in self.LOOP_INTERVAL_OVERRIDE:
                        target_cycle = self.LOOP_INTERVAL_OVERRIDE[emote_id]
                    else:
                        target_cycle = self._emote_sleep(emote_id, duration)
                    elapsed = time.monotonic() - call_time
                    sleep_time = max(max(target_cycle, 6.0) - elapsed, 0.05)  # min 6s cycle for user loops
                    await asyncio.sleep(sleep_time)
        except asyncio.CancelledError:
            pass
        except Exception as e:
            log_crash("loop_emote", e)
            print(f"Error in loop_emote: {e}")
        finally:
            if self._loop_tasks.get(user_id) is current_task:
                self.looping_users.pop(user_id, None)
                self._loop_tasks.pop(user_id, None)

    async def loop_random_emote(self, user_id):
        current_task = asyncio.current_task()
        try:
            while True:
                if not self.looping_users.get(user_id, False):
                    break
                if self._loop_tasks.get(user_id) is not current_task:
                    break
                if not self.is_connected:
                    await asyncio.sleep(2)
                    continue
                free_keys = [k for k in self.emote_keys if self.emote_dict[k][0] not in self.paid_emotes]
                emote_name = random.choice(free_keys if free_keys else self.emote_keys)
                emote_data = self.emote_dict[emote_name]
                emote_id   = emote_data[0]
                duration   = float(emote_data[1])
                try:
                    call_time = time.monotonic()
                    await self.highrise.send_emote(emote_id, user_id)
                except Exception as e:
                    err_str = str(e).lower()
                    # FIX: stop hammering a dying connection instead of retrying every 1s.
                    if "closing transport" in err_str or "not connected" in err_str:
                        self.is_connected = False
                        break
                    if "not free" in err_str or "not owned" in err_str or "emote" in err_str:
                        self._record_paid_emote(emote_id)
                        print(f"[PaidEmotes] Random loop detected paid emote: {emote_id} | error: {e}")
                    await asyncio.sleep(1.0)
                    continue
                target_cycle = self._emote_sleep(emote_id, duration)
                elapsed = time.monotonic() - call_time
                sleep_time = max(max(target_cycle, 6.0) - elapsed, 0.05)  # min 6s cycle for random loops
                await asyncio.sleep(sleep_time)
        except asyncio.CancelledError:
            pass
        except Exception as e:
            log_crash("loop_random_emote", e)
            print(f"Error in loop_random_emote: {e}")
        finally:
            if self._loop_tasks.get(user_id) is current_task:
                self.looping_users.pop(user_id, None)
                self._loop_tasks.pop(user_id, None)

# ── ENTRY POINT ──────────────────────────────────────────────────────
import subprocess
import sys
import signal as _signal

if __name__ == "__main__":
    import time as _time

    # ── CREDENTIALS — read from environment variables for security ────
    # Set these before running:
    #   export HR_ROOM_ID="673a9012dcd373b903936bad"
    #   export HR_API_TOKEN="<your_token_here>"
    # On Replit: add them via the Secrets tab (padlock icon).
    _HR_ROOM_ID  = os.environ.get("HR_ROOM_ID",   "673a9012dcd373b903936bad")
    _HR_API_TOKEN = os.environ.get("HR_API_TOKEN", "")

    if not _HR_API_TOKEN:
        print(
            "[Main] WARNING: HR_API_TOKEN environment variable is not set!\n"
            "[Main] Add it to your Secrets/environment, e.g.:\n"
            "[Main]   export HR_API_TOKEN='your_token_here'\n"
            "[Main] Falling back to hardcoded token — INSECURE, fix before sharing code."
        )
        _HR_API_TOKEN = "3dd2d653c53ba91f0446137334b2d060a6718ceddc717a20ee3c15bf5ee39560"

    _child_proc = None  # holds current Popen child so SIGTERM can be forwarded

    def _forward_signal(signum, frame):
        """Forward SIGTERM/SIGINT to the child process so it can shut down cleanly."""
        global _child_proc
        if _child_proc and _child_proc.poll() is None:
            try:
                _child_proc.send_signal(signum)
            except Exception:
                pass

    _signal.signal(_signal.SIGTERM, _forward_signal)
    _signal.signal(_signal.SIGINT,  _forward_signal)

    _retry = 0
    while True:
        _start = _time.time()
        _child_proc = subprocess.Popen([
            sys.executable, "-m", "highrise",
            "main:MyBot",
            _HR_ROOM_ID,
            _HR_API_TOKEN,
        ])
        returncode = _child_proc.wait()
        _child_proc = None
        _uptime = _time.time() - _start
        # Reset retry counter after a stable session — avoids permanent 60s backoff
        if _uptime > 60:
            _retry = 0
        _retry += 1
        # Code 0 = SDK exited cleanly (WS dropped or bot stopped) → reconnect fast
        # Code != 0 = crash → brief backoff before retry
        # -15 = SIGTERM (intentional shutdown) → exit loop cleanly
        if returncode in (-_signal.SIGTERM, -_signal.SIGINT):
            print("[Main] Received shutdown signal — exiting.")
            break
        if returncode == 0:
            wait = 3   # clean WS drop — reconnect fast
        elif _uptime > 10:
            wait = 5   # ran fine then crashed — reconnect fast
        else:
            wait = min(10 * _retry, 30)  # rapid crash loop — back off
        print(f"[Main] SDK exited (code {returncode}, uptime {_uptime:.0f}s), retry #{_retry} in {wait}s...")
        _time.sleep(wait)
