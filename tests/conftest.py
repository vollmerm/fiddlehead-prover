import os
os.environ.setdefault("FIDDLEHEAD_STRICT_REPLAY", "1")
import fiddlehead.proof as _p
_p.STRICT_REPLAY = True
