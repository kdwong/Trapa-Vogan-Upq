# Local reading and verification

The [paper blueprint](../Trapa-Vogan-Upq.md) links the mathematical text,
dependency diagrams, and Lean declarations. Open [progress.html](../progress.html)
from a local checkout for the offline reader.

## Build

Use Lean 4.33.0 through Elan. Run the following commands from the repository root.

```sh
cd lean
lake build Upq
lake env lean --trust=0 Audit.lean
lake env lean --trust=0 --run scripts/Replay.lean --used-libraries
```

The Lake manifest pins Mathlib and the real covering group library. The
[source record](../lean/verification/foundations.tsv) gives the digests of the
included ABPTV and FPP sources. Two comments have updated mathematical
notation. The declarations agree with the verified sources. The other Lie integration sources inspected during
kernel replay are listed in [ABPTV's source record](../lean/vendor/ABPTV/SOURCES.json).
A fresh build creates its compiled files locally.

## Blueprint rendering

Node.js, KaTeX, and Graphviz are needed to regenerate the two HTML readers.
From the repository root, install KaTeX locally and run the renderer.

```sh
npm install --no-save --package-lock=false katex@0.19.1
node scripts/render.cjs
```

The source Markdown and resulting HTML are both included. The
[verification record](../lean/verification/README.md) describes the archived
proof comparison and its baseline files.
