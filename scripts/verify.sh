#!/bin/sh
# Exact certificate replay. Run from any directory.
set -eu
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
python3 metric_probe.py
python3 four_candidate_rule.py --all-small
python3 randomized_probe.py
