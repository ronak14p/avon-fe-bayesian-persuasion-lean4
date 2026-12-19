#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
export SOURCE_DATE_EPOCH=1797638400
lean --version
lake build
lake env lean Audit.lean > axioms.txt
lake env lean Statements.lean > statements.txt
python3 - <<'PY'
from pathlib import Path
import re
files = sorted(Path('.').glob('*.lean'))
src = '\n'.join(f.read_text() for f in files)
assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',src)
names = re.findall(r'^theorem (\w+)', src, re.M)
assert len(set(names)) == len(names) == 36
audit = Path('axioms.txt').read_text().splitlines()
assert sorted(audit) == sorted(f"'Disclosure.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names)
statements = Path('statements.txt').read_text()
tex = Path('main.tex').read_text()
for name in names:
    assert re.search(r'^Disclosure\.'+name+r'\b', statements, re.M)
    assert '\\name{'+name+'} &' in tex
print('PASS  36 declarations, assumption rows and axiom lists')
PY
python3 verify.py | tee verification.txt
tectonic -C -Z deterministic-mode --keep-logs main.tex
if grep -E 'Overfull|Underfull|Warning|undefined references|Missing character' main.log; then
    exit 1
fi
rm main.log
test "$(pdfinfo main.pdf | awk '/^Pages:/ {print $2}')" = 11
if { cat *.tex; pdftotext main.pdf -; pdfinfo main.pdf; } |
  grep -Ei '/home/|/mnt/|/Users/|[[:alpha:]]:\\|D-0[0-9]{3}|d07[0-9]{2}|_[0-9]{4}|[[:alnum:]_-]+@[[:alnum:]]+\.'; then
    echo "Check manuscript for private information" >&2
    exit 1
fi
if strings main.pdf | grep -E -i '/home/|/mnt/|/Users/|d07[0-9]{2}|_[0-9]{4}'; then
    exit 1
fi
echo "PASS  11 pages and metadata scan"
sha256sum --check --strict SHA256SUMS.txt
