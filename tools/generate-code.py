#!/usr/bin/env python3
"""Write the runtime bytecode of the verifier, as geas assembles it, as a Lean constant."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HEX = ROOT / "evm/bytecode/leanxmss.hex"
MANIFEST = ROOT / "evm/bytecode/leanxmss.json"
OUTPUT = ROOT / "LeanXmssFv/Code.lean"

HEADER = """\
module

public import EthLib.Execution.Proofs.Evm.Logic.NatCode

/-!
# The runtime bytecode of the leanXMSS verifier

- The code that geas v0.3.3 assembles from `evm/asm/main.eas`, as `evm/bytecode/leanxmss.hex`.
- `tools/generate-code.py` writes this file, and CI checks it against a fresh assembly.
- One big-endian number holds the code, so a fact about a byte costs the same at every position.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Execution.Evm.Logic

"""


def runtime_bytes(path: Path) -> bytes:
    """The bytes of a hex file."""
    return bytes.fromhex(path.read_text().strip())


def render(code: bytes) -> str:
    """The Lean file of the runtime bytecode."""
    digest = hashlib.sha256(code).hexdigest()
    return (
        HEADER
        + f"/-- The size of the code: {len(code)} bytes. -/\n"
        + f"def CODE_SIZE : Nat := {len(code)}\n\n"
        + "/-- The code as one number, the first byte highest. -/\n"
        + "def CODE_NUMBER : Nat :=\n"
        + "  -- One literal on one line, which Lean elaborates at once.\n"
        + "  --\n"
        + f"  -- Its SHA-256 is `{digest}`.\n"
        + f"  0x{code.hex()}\n\n"
        + "/-- The runtime bytecode of the leanXMSS verifier. -/\n"
        + "def CODE : ByteArray := NatCode.ofNat CODE_NUMBER CODE_SIZE\n\n"
        + "end LeanXmssFv\n"
    )


def main() -> int:
    """Write the file, or with --check fail if it differs from what would be written."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if the file is stale")
    args = parser.parse_args()
    code = runtime_bytes(HEX)
    manifest = json.loads(MANIFEST.read_text())
    # The manifest of upstream names the digest and the size of the deployed code.
    if hashlib.sha256(code).hexdigest() != manifest["sha256"] or len(code) != manifest["byte_length"]:
        print(f"{HEX} is not the code that {MANIFEST} describes", file=sys.stderr)
        return 1
    text = render(code)
    if not args.check:
        OUTPUT.write_text(text)
        return 0
    if OUTPUT.read_text() != text:
        print(f"{OUTPUT} is not the bytecode of {HEX}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
