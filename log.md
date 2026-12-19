# Work log for PC-90318

This is a technical summary of the research and verification stages. It is not a session export. No private chat transcript or account data is included.

## Starting point and comparison

The earlier project established the bound 63. We reviewed the changed partitions, width estimates and quotient argument in [Zhang and Cui, revision fb17eae](https://github.com/DelicateNorman/pc-90318-cut67/blob/fb17eaea6524bebaa60f9182e5d5238c7302dbe6/submission/proof.md). On 20 December 2026 (Moscow time), the [problem page](https://openrsi.foundation/openrsi-physics/commons/p/PC-090318/) listed 67 as the strongest accepted lower bound. GitHub issue searches for 90318 and Majid in the Physics Commons repository returned 3002, 3122, 3250 and 3368. We also searched public GitHub repositories for pc-90318 and checked the [OpenAlex record](https://openalex.org/W7242007385) of Majid's preprint. This is a scoped comparison, not a claim of exhaustive priority.

## Proof development

1. The earlier order and degree bounds alone leave degree 16 at order 67. The sharpened missing-block counts and the four-singleton argument give residual67. Its alternatives are independent neighbours, two active blocks of total size 14, or two of total size 10.
2. With two singletons the elementary dimension estimate alone did not rule out 21 joint columns. The product-space argument forces at least 22. The article gives a rank-one matrix calculation, while the Lean development uses circuits and the strict product-space inequality.
3. For an independent neighbourhood the earlier layer count was insufficient at the new order. We used the Gram matrix of columns missing a component, including internal columns. Two seven-label components need at least 51 columns against a capacity of 50. Two components covering all labels force bipartiteness. The remaining quotient has dimension at most two and allows at most three distant vertices.
4. With six singletons, checking an implication about masks alone left a gap. We derived the groups from row differences, proved their partition property, encoded the Gram rows and transferred the finite alternatives back to graph incidences. The final contradictions are 13 versus 15, at least 24 versus at most 22, and 24 versus 16.
5. The separate Python calculation (`python check_six.py`) counts 548 ordered list configurations of the first type and 60 of the second, all at length 11. These are counts of ordered mask lists. The Python output in python-check.txt is supplementary.

## Builds and checks

We used Lean 4.19.0 on Windows. The previous stages are recorded in check.txt, extension.txt, step67.txt, masks.txt and endlog.txt. At the final stage SHA-256 comparisons confirmed that the 87 earlier Lean sources matched the baseline. In a separate build directory we reused their compiled objects and recompiled all 23 additional modules in the order in Check.sh, with LEAN_PATH set to that directory.

```sh
lean --version
lean -j 2 -s 65536 -o Order69.olean Order69.lean
lean -j 2 -s 65536 -o Audit69.olean Audit69.lean
```

These last two commands assume all preceding modules have built. For a full source build use Check.sh or Check.ps1. The complete final-stage output is check_output.txt. The unused-hypothesis warning for Ten.nd is harmless. No sorry or native_decide occurs in the Lean sources. Audit69 verifies the three branches, the finite enumeration and the transitive axiom set.

The manuscript was built with Tectonic and rendered using Poppler. Earlier attempts required fonts absent from the local TeX cache. The final build used available fonts. The proof archive was unpacked and its 130 manifest entries verified. SHA-256 of Lean69.zip is 0dd5b14f0b2f2f761bcc7a78cae65803d7743a1408bdd22b3b86f8f808569cdb.

## Attribution and limitations

Nataliya Polikarpova is the submitting contributor. OpenAI Codex (GPT-6) developed the proof arguments, carried out the formalization and checks and drafted the manuscript. Tools included Lean, PowerShell, Python, JavaScript, curl, Tectonic and Poppler. This work proves the graph-theoretic implication only. There is no construction at 69 and no proof for unbounded order.
