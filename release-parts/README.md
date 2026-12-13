# Original distribution, split for transport

All 20 binary parts are consecutive byte ranges of the unchanged v1.0.1 ZIP. The first 19 are 1,200,000 bytes each; the last is 12,792 bytes. Run `python3 assemble_release.py` from the repository root to reconstruct and verify the original 22,812,792-byte archive. Its SHA-256 is recorded in `../RELEASE_SHA256.txt`. These are transport parts, not separately compressed archives.
