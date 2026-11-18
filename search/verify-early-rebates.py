#!/usr/bin/env python3
"""Replay all reconstructed interval and separation checks with Python 3."""
from verify_early_rebates import local, two_records, triples, many_records
from three_records import check_three
from four_records import replay

if __name__ == "__main__":
    local()
    two_records()
    triples()
    check_three()
    replay()
    many_records()
