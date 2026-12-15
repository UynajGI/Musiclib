"""Extract the frozen ScoreData v1 payload from a Composer certificate input."""
import json
import sys
from pathlib import Path

if len(sys.argv) != 3:
    raise SystemExit("usage: extract_score_data.py CERTIFICATE.json OUTPUT.json")
certificate = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
if certificate.get("format") != "musiclib.composer.certificate-input" or certificate.get("format_version") != 1:
    raise SystemExit("unsupported certificate input")
score_data = certificate.get("score_data")
if not isinstance(score_data, dict) or score_data.get("version") != 1:
    raise SystemExit("certificate has no ScoreData v1 payload")
target = Path(sys.argv[2])
target.parent.mkdir(parents=True, exist_ok=True)
target.write_text(json.dumps(score_data, ensure_ascii=False, separators=(",", ":")) + "\n", encoding="utf-8")
