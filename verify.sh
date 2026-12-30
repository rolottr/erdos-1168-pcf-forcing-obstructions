#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -I checks/hygiene.py
sha256sum -c SHA256SUMS
python3 -I checks/upstream.py "$@"
python3 -I checks/gate0.py
