#!/usr/bin/env python3
"""The two largest stack frames of the guest are together smaller than its guard zone
(`guest/src/main.rs`), so an overflow cannot jump over the zone: a function that calls saves its
return address at the top of its frame, and only the last one, which calls nothing, may not. Usage: check-frames.py GUEST_ELF"""
import glob, os, re, subprocess, sys

main = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "guest/src/main.rs")).read()
zone = int(re.search(r"GUARD_BYTES: usize = (\d+) << 10", main)[1]) << 10
tool = os.path.expanduser("~/.risc0/toolchains/*cpp*/*/bin/riscv32-unknown-elf-objdump")
objdump = sorted(glob.glob(tool))[-1]
lines = subprocess.run([objdump, "-d", "-C", "--no-show-raw-insn", sys.argv[1]],
                       capture_output=True, text=True, check=True).stdout.splitlines()
number = r"(-?(?:0x)?[0-9a-f]+)"
frames, function, regs, frame = {}, None, {}, 0
for line in lines:
    if m := re.match(r"[0-9a-f]+ <(.*)>:$", line):
        function, regs, frame = m[1], {}, 0
        continue
    if not (m := re.match(r"\s*[0-9a-f]+:\s+(\S+)\s*(\S*)", line)):
        continue
    op, args = m[1], m[2]
    # The constants that large frames are made from.
    if op in ("lui", "li") and (m := re.fullmatch(rf"(\w+),{number}", args)):
        regs[m[1]] = int(m[2], 0) << (12 if op == "lui" else 0)
    elif op in ("add", "addi") and (m := re.fullmatch(rf"(\w+),\1,(-?\d+)", args)) and m[1] != "sp":
        if m[1] in regs:
            regs[m[1]] += int(m[2])
    # A function lowers `sp` in one or more steps: their sum is its frame.
    elif op in ("add", "addi") and (m := re.fullmatch(r"sp,sp,-(\d+)", args)):
        frame += int(m[1])
    elif op in ("add", "sub") and (m := re.fullmatch(r"sp,sp,([a-z]\w*)", args)):
        if m[1] not in regs:
            sys.exit(f"{function}: a frame of an unknown size: {line}")
        size = regs[m[1]] % 2**32
        size = size - 2**32 if size >= 2**31 else size
        frame += max(0, size if op == "sub" else -size)
    # `auipc`, `lw`: the start of the program sets its first stack. `mv`: `on_stack`.
    elif args.startswith("sp,") and op not in ("auipc", "lw", "add", "addi", "mv", "sw", "sh", "sb") and op[0] != "b":
        sys.exit(f"{function}: `sp` changes in another way: {line}")
    frames[function] = frame
large = sorted(((n, f) for f, n in frames.items()), reverse=True)
print(f"guard zone: {zone} bytes; the largest of {len(large)} functions:")
for n, f in large[:3]:
    print(f"  {n:6} {f[:90]}")
two = sum(n for n, _ in large[:2])
print(f"  {two:6} the two largest together")
sys.exit("two frames are not smaller than the zone" if not large or two >= zone else 0)
