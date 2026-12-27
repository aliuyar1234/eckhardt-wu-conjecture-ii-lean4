# Verification of the counterexample to Problem LXXXVI

[Preprint](https://doi.org/10.5281/zenodo.25697868) · [Proof revision](https://github.com/aliuyar1234/eckhardt-wu-conjecture-ii-lean4/tree/ac7b85ff3b59bf5ce78ef59485b618465585c62d) · [Public theorem](Audit.lean#L12-L73)

## Statement

The declaration `eckhardt_wu_counterexample` in [Audit.lean](Audit.lean) has no hypotheses. The following clauses concern a single group $G=H\rtimes_\alpha\mathbb Z$.

| Lines | Assertion |
| --- | --- |
| [12–25](Audit.lean#L12-L25) | Local finiteness of $H$, local implementation of $\alpha$ by conjugation, finite generation of $G$ and membership in every class containing finite and abelian groups and closed under directed unions and extensions |
| [26–29](Audit.lean#L26-L29) | A finite generating set $S$ with $\lvert S^n\rvert\ge 2^n$ for every $n$. For every finite generating set and all natural $C,d$, some symmetric word ball has size greater than $C(n+1)^d$ at its radius $n$ |
| [30–38](Audit.lean#L30-L38) | Left translation on $\ell^2(G)$, its closed linear span and the unique extension of each unitary representation to a unital star homomorphism |
| [39–48](Audit.lean#L39-L48) | Two-colour approximations of the concrete regular algebra |
| [49–60](Audit.lean#L49-L60) | The same approximations for every full realization, specified by dense span and the universal property |

For each finite set and positive tolerance, both maps through $D\oplus D$ are completely positive contractions, with $D$ finite-dimensional. The outgoing map preserves every zero product within each colour and is contractive on the whole sum. These clauses give the upper bound of one in [Kirchberg–Winter, Definition 3.1](https://arxiv.org/pdf/math/0207164#page=5).

[GroupAudit.lean](GroupAudit.lean) isolates the group argument. [EW.lean](EW.lean) imports the completed construction. The main audit reaches all 104 library modules. [Inspect.lean](Inspect.lean) checks the elaborated theorem types, including inferred arguments, and the axioms used by their proofs. It also examines project declarations for non-total definitions, compiled overrides, proof holes and additional axioms.

The [paper](PAPER.pdf) derives equality from the circle quotient and identifies the locally finite group using Hall’s theorem. The Lean proof uses the explicit finite towers. An alternative argument via an AF corner lies outside the formalization.

## Reproduction

Use a fresh Linux checkout with Git, Bash, Python 3 and [Elan](https://github.com/leanprover/elan). The [toolchain](lean-toolchain), [Lake configuration](lakefile.toml) and [manifest](lake-manifest.json) pin Lean and its dependencies. From the repository root run

```sh
lake exe cache get
bash verify.sh
```

The [script](verify.sh) clears inherited Lean paths and defaults to two Lean threads. It checks the source options and excluded tokens, runs the build and compiles the three standalone files with strict options. It compares the resulting object names with the source list before the two kernel checks. The core commands are

```sh
lake build
out=.lake/build/lib/lean
for name in Audit GroupAudit Inspect; do
  lake env lean -DautoImplicit=false -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
lake env leanchecker -v EW Audit GroupAudit Inspect
lake env leanchecker --fresh -v Audit
```

## Recorded replay on December 27, 2026

The original run used x86-64 Linux, cached dependencies and an empty project build directory. The table reports the supplied replay transcript. The release preparation checked source identity separately.

| Check | Recorded result |
| --- | --- |
| Lean | 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| Lake | 5.0.0-src+8ace68f |
| Mathlib | v4.37.0, commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` |
| Source scan | 107 Lean files, 9,752 lines. Strict options and exclusions passed |
| Build | 6,719 jobs including dependencies |
| Standalone checks | `Audit`, `GroupAudit` and `Inspect` passed |
| Main theorem type | 283 distinct constants from Lean Init and Mathlib, zero project constants |
| Group theorem type | 78 distinct constants, zero project constants |
| Declaration scan | 1,811 declarations checked |
| Module replay | All 107 project modules passed |
| Fresh replay | `Audit` and its imports passed, exit status 0 |

```text
'eckhardt_wu_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'exponential_elementary_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Independent human peer review is pending.

## SHA-256 record

All 111 inputs matched the original manifest byte for byte. The table preserves its paths and order. The proof revision adds only the license and ignore rules. The preprint and release documentation are outside the comparison.

- Original source manifest SHA-256 — `0d7dcaada0c19a480040fc21c56b26d76a86720ff273e4853d06c3d30f215316`
- Original replay transcript SHA-256 — `35efd22d398138a313bb45a2a9362bdc292d9c2f74c1db7ce71f03c4a2ad66ad`

With GNU `sha256sum`, check the files from the root of the documentation checkout. The proof revision itself contains only the sources, build inputs, license and ignore rules.

```sh
awk -F '`' '/^\| `/ && length($4) == 64 {print $4 "  " $2}' VERIFICATION.md | sha256sum -c -
```

| Path | SHA-256 |
| --- | --- |
| `EW/Action.lean` | `5cf50be6bf69cb921f56f2c81576de996c27b6b2a260bc28be22615c40a36cb5` |
| `EW/Align.lean` | `0bc9717f35359c22687cebcc19c1f48c7614b59a5145ebf5fa387684f9581083` |
| `EW/Atoms.lean` | `a6dc31e09cbda99932238c586c96f9f4b2165e0e09432d916e080c8d101e13f7` |
| `EW/Average.lean` | `72ff805839a39ca44d8dd97f46face2fc74e39092540783d6e9d97d137760dbc` |
| `EW/Backward.lean` | `cbbda96aecc39cbe02ea4681ad7e1be4ce8b6dfeeada463a4c13f5dc9e0fa0f8` |
| `EW/Balls.lean` | `6e49e64625d2f44671f42ee1a0dfcd3123a4f9663cc45da6f3b062c4b8da9577` |
| `EW/Base.lean` | `bfd3dff0dadb724a9607a4c495d473f11d5e2c0ec3d5aed1f3a7031a84c465a1` |
| `EW/BasisChange.lean` | `4d2e5a0ee1e7cc19ee08660367c455cb761cbfb226bd64bf138adb3f007b781b` |
| `EW/BitAction.lean` | `541cde49eba80ba1d1e777fe4f9b3200ed018db304313f67e7fb46e4d42291b7` |
| `EW/Closing.lean` | `fd8c97b74a603dde5e6db55bda6d0a3bbb6a343cd303f44228e82bfabcf86740` |
| `EW/Coefficients.lean` | `5858f364eb1239b13810f3588d1451d601419a13cfeaccbaf89e2bfcfcbeaa43` |
| `EW/Compare.lean` | `ac9a25b4dcd1de9667e369840d4690086de7b6a91fe70d44363fa7d0b74dcc29` |
| `EW/Conjugacy.lean` | `a203a5142819e6692fb5f0f1214bc770453361249a28f7ce21b6cd0acb3c7ed8` |
| `EW/Convergence.lean` | `bd82be110588aed0e33c232d1d027c871bbe17c40daf47f7c32e02f397e0c97c` |
| `EW/Corner.lean` | `208cae835116fbc7122284d40b0927f2ca3977604093eba5275b2d12396278c2` |
| `EW/Correction.lean` | `13ea8288e3869b2c27cec49be0e846139eb63a7f6497f008c76cabe4e0e48328` |
| `EW/CorrectionUnit.lean` | `44bf8ea3bd72485db78268877ddbfd2c23db304d46e8988c91c55c0c69b27df6` |
| `EW/Counting.lean` | `ad5fd5bf34a764838ab2d0c58fadee972e907f7e125484eca5b042b78d8fbc04` |
| `EW/Cover.lean` | `5a5288cf8e9ddc610993ef3ded9bb69fd80d2ab0551b8ed2733936ad8ba75588` |
| `EW/Cut.lean` | `1439e5c2d51dcfda5b125f8a0f40c4e2f8d8fbdc5abad63282f84a2f0a468b5e` |
| `EW/Cycles.lean` | `0a7464c2a1181f04a18efeeb549ddabbfec83c16dfefd2256124d2ee5113bc77` |
| `EW/Diagonal.lean` | `c3eac746316310efcc40fd1e32612ac17b5d218836716e7e9fd1c030da71c7ad` |
| `EW/Disjoint.lean` | `0ffe14ca858bfb797056811e3e488bb07e1fe1084506b6f4781035f82a5cb3ed` |
| `EW/Drift.lean` | `51985e2537f8d839a297b56f523938944b3de5c6b62a2cd787173b4e23167796` |
| `EW/Evaluation.lean` | `252c51f249318cab231076134b8c01758ea335a8d2cb18f43c1705cd62c3cfc2` |
| `EW/Events.lean` | `0cb59d45e5a5026d2da7907ec60b886c1f6bc4d24ef309e12a98bb208bf219df` |
| `EW/Expand.lean` | `b29c380c247d29a1fce5be0ed9245012390c9b7ad8917fb50fd1121cb71dbeea` |
| `EW/Extend.lean` | `9ee78818c7cc56f10afdfa98f7c432a53ff061c778916c0675092f6a03486e38` |
| `EW/Faithful.lean` | `0a492e03258ab38219d40d86871b32a1c311560cbf08cb90ece89f62edd08288` |
| `EW/Folner.lean` | `1f3c70c91f917eeae2b4dc5062e5b718fb6613ca359cb7014760f5a1aa736370` |
| `EW/Fourier.lean` | `db245b7afcf15c63dcf56cd4f99bb7c62e852653fcb2c552a98c4385429034ba` |
| `EW/Frame.lean` | `2bcd3a46a9c6e8a228b4006686605f5ec4914a4f1eabad306c28f6ce0003e394` |
| `EW/FrameMean.lean` | `3451f17c2789b8ba5456cb876c9f6e9bdde374eb3d8b1901be720f02c6d244d9` |
| `EW/Frequencies.lean` | `9483dc9abff5ababb9ea5ebb5b092a498f84a4defce9eef3d5c95fa8b2cb5bc0` |
| `EW/Full.lean` | `252bae9d791379ea8083dcdca4f5571796355e2f58746011609878b10c5d7590` |
| `EW/Geometric.lean` | `c074a525caa79e7b932cdca1eec5db7081034676f5ba9ab16ecfe357c8954957` |
| `EW/Gram.lean` | `828c920c3812079b4578872f25a09c7f15f7775fdd13c6e85103117dd3877e71` |
| `EW/Group.lean` | `e7dd200bff28223ae0fcf05a6b7c3a4a911388057c888333fb09fb528e1b1a5c` |
| `EW/Hats.lean` | `834034c109580e5fc0023037a6cc6e662476e1cdac28204dfce278f5ee8104ed` |
| `EW/Implement.lean` | `c736aab8eb46ceac1b234f54cf85c0116e3ee5bc7f9efc16f93f420aa90e9dff` |
| `EW/Independent.lean` | `b85f3432ecd08c244ea392168b3491d2d7f39764341ecd64750158f2a1569534` |
| `EW/Interpolation.lean` | `5af2b1225c9864bbb7154c2586f45064e427c6c77a37610c201afca845a60a62` |
| `EW/Intervals.lean` | `770b92660508299363d1ac4e9831f03748fd43e7022c82745fd83132bfe8741a` |
| `EW/Join.lean` | `4895b19e4feac307e41fa67c16bd8ec02ced3ccc493a4090807df88ccb4adfc5` |
| `EW/Kernel.lean` | `1be9165733f92f5d075877903dfc9daaa190af6dbe4526200afb3e5e3ecbe1e1` |
| `EW/Ladder.lean` | `bb8bf6d6b4783e9a6f67e76a55387cd6360bb08da6517b557c20a246338c7099` |
| `EW/LampCorner.lean` | `93840c7d9b0e4cf4643da38492707a7d102dce9f9095b4484783a378982d3904` |
| `EW/Lamps.lean` | `652bde95a178ec14516e548f2c1c8bee668d9a243d9e58495b4dc1c278a519b6` |
| `EW/Limit.lean` | `2dfeaedadc42fdac640d98ac08d866f3e5fc1a85c0fea5d161258fb86c2a9d92` |
| `EW/LocalCircle.lean` | `5e5b4249c12acf7ced420989be960cc985978cbbec6686bbe8bf50fe29e5865b` |
| `EW/LocalModel.lean` | `967a70b7f5fe7ebde4bda137c19bdc2f7e492fa52c2d5e5faa9ab49a96d66e34` |
| `EW/MarkerCounts.lean` | `387e97c020860d38d50a53d8cbb05290492064d41255a23b0021140db2c4295f` |
| `EW/Markers.lean` | `956c8c671b60784ecd0cafaa3c24824c7598fe1aba12fae5a80d4da77e3c630e` |
| `EW/Match.lean` | `b90be03ea2e2eccb44ffeb456091b20a11682afb82bb173b30ceafa6756e3bc4` |
| `EW/MatrixEntry.lean` | `a5bf74ad04129df16b045afe9651782f141eaca9f14cd92be780ae2c2be120bf` |
| `EW/Mesh.lean` | `bdb9776adeae0241c4997eb67a7464bff2363fdf8e853d9c8cfc278a22da0222` |
| `EW/Model.lean` | `341e53e3d6afc8e122999e796756794d4faefdea5f222be3699f8015e4ac04a1` |
| `EW/NoGrowth.lean` | `9b28ac55be1d02ec6a5cb424d0f63122073fa16cd1a8de5b54a61336adaf5a08` |
| `EW/Normalize.lean` | `574f096d17512a9028b62de3800698c71e4ee3e968e1e1f9c00592a105c7e1e7` |
| `EW/Orbit.lean` | `51245878c0c5634e84ec84302d116e43bc2258edea187e9277f343e8575842cb` |
| `EW/Patch.lean` | `39927cc69e4b8bbcc802ad16974061b32dfcc6d402313341ffe48b2d52095dd0` |
| `EW/PatchCovariance.lean` | `f17e336b8851a8f0735242cef984c0511a0913e84b61ab5fcd1412f3ce81136e` |
| `EW/Path.lean` | `612cbe040ea5355f1cb7272dbbac8ee017a87d3f56afbbb450cf8ed6aaff6a66` |
| `EW/Phases.lean` | `50eea14e5c485a4dbe49b607f8690a29db884b9b42d3c5b871c2b7c2f5720b3d` |
| `EW/Place.lean` | `ed8bb9cc2df3f1e335f0b98a2c8fbf56f5d66abd8dea3a47eb92d1d3b956a04e` |
| `EW/Plane.lean` | `b22c2e8f7f4b62083aebae73693e2bb6b8a1992e9604d09b34e42e6abeb507f0` |
| `EW/PlaneUnit.lean` | `2475766ac3459b90135e21523d96271b5849368a08a87748be1168f08bdf76aa` |
| `EW/Polar.lean` | `61981e77228a7e8ea5ed4292b004fb8fd9ab02c228fdcb4e32f92cedae71cfdb` |
| `EW/Ports.lean` | `d09934613f67676584986dac92f2b74fc2df7f6b94dd3204d6ea2db9b14af0cc` |
| `EW/Projections.lean` | `17d78b69319250b82a2754ce71994d003f8cb12c2872cf78d6ad0bea80e14c99` |
| `EW/Rank.lean` | `b348c60e90884cac1a93e12d61af94393312a742913137523807d6e9bb5938cd` |
| `EW/RankGroup.lean` | `6ffe0436ed0de77cacde4038f4795b80c29e7096fd8b4cd1eaeeb796dec97cce` |
| `EW/Reduced.lean` | `b0f4e4934a63b1f1a80bebc799ea1e51149e0f75e2362c267ef5dd8251d7cede` |
| `EW/Reduction.lean` | `e58b17d0f3439392de056a70bc609af1e199bf1ed271fc51cb93220d250829f4` |
| `EW/Region.lean` | `94fd66cf74f9a5a11e0f80e08bd0904940c06c7470c0aebd7545e7e964615c4e` |
| `EW/Regular.lean` | `93db8f14597eb1e97c55568ac0cd86e6ea443fc14f932632bdf178a99ba44507` |
| `EW/Rich.lean` | `2174692f8acf060cc9754ac7cf253a25aba324ab7ea225b5476d5e819aad27bd` |
| `EW/Rohlin.lean` | `ba5320d73eb05062195672b93f44e2a3dd12c69cd511ae4987cfa2a11ca3d11c` |
| `EW/Rotation.lean` | `b3da8919695d162cf0fecc6d9f367a6e901c0851edce57d2b4fae47df6814b3c` |
| `EW/Rounds.lean` | `62983f4e6c9c1167a5783f517e3698fd52108c7b2d04b765991fda9c9a5d5905` |
| `EW/Sampling.lean` | `bc8ff72617818bcf28f46e5fd730dfef55e6e4d14f4e4e78bc3f9699d84b77fd` |
| `EW/Select.lean` | `c4eaa70bbbf765863cd262df1091e9c9cb2c139daaf9ff0d4def8363abb9803a` |
| `EW/Shear.lean` | `9a4f1baf2e5c267eb16db1165b2611c52b7233c859d3bc07c02f0f3cdf964b52` |
| `EW/Sheets.lean` | `37593425a4f7e937b095cca8dd9b924789b7a2f315ae56e403352e7de7bfb89a` |
| `EW/Signs.lean` | `f94fae01cd46ff53adacfdb65220594e32cf631f7447784c0b105647822bb9b3` |
| `EW/Sites.lean` | `1478f878e96dcc2fac0052f8fb2eb25e7bf48edd76e50be2914ea3936b8d997d` |
| `EW/Spectrum.lean` | `3c9e010447a3111fb2532003d7fb375ef1e137cd8de9239d6b917ae6c4b49e5b` |
| `EW/SpectrumHats.lean` | `389bbdd2ee4c33eb35e7d53ef52c57f95ad64dec53f7408fcba70a10caacefb4` |
| `EW/Split.lean` | `6b6907e8b0ad26e42ef03d07fdfde4684a344041ee89619f662e3a21bdf5dc3d` |
| `EW/Stack.lean` | `246b16dd608bebc25a09cceb763f23eb06235ff3c7d36b668dd5448f03415843` |
| `EW/Stages.lean` | `42c0d0ed1c6f8d2b1713fd9578576236e544df5175c42d44a89d5a99c01b9e5a` |
| `EW/Strings.lean` | `27d6d38c5d55732d7cd5b4bdcdf37b19086a1a3ce01108de2bc1a8e4944d9ad2` |
| `EW/Support.lean` | `2c4b56232e47a99241b7b6a850970f16e3aaad2cb45ef7728e12bcbc3a9ce7fd` |
| `EW/Swaps.lean` | `e7af1ba72621112e62ae0b8f8abff73d0c82d7ee6dedff10dde3c385efd8340b` |
| `EW/Sweep.lean` | `398ca5d1001e5eb09e0a6d012c3b1ff8a7c30b85c389eacdeb4d37ce6c55d46b` |
| `EW/Trace.lean` | `1f4349284d093934e39aaaff3e19f68ce2f195d4064a68610be761b2727a7801` |
| `EW/Triples.lean` | `406231ccf3c96fc1a073ae01cb06d4496d3e42e26ba72a5ed385139b0c691768` |
| `EW/Twist.lean` | `dbd43ed79a6b7f98fdd571e53bd2d9486c63d8d26c53ce017b819557f4186bb5` |
| `EW/TwoTowers.lean` | `8a22f5bf367d905853690b3346e321165bb2120a7d8ea3bab14511bfaa401c3c` |
| `EW/UCP.lean` | `afd39225d4afa826aba1a0b515cdf2d45ee5aa9b6ae9e62654ce0812783e3cdf` |
| `EW/VectorTrace.lean` | `d6865aa3ffe87d58e6bff2251e4266caf098c0afc6706a3c96df0abbec3af5ab` |
| `EW/WindowMap.lean` | `e59566b832208cab393c7be3a0dc13f926e076f48d93483c3c570fd08f0afddd` |
| `EW/Windows.lean` | `75b6af5eecc3d92a96d28ae139fd1f9d97f195e00a0bb068506f2ce2a302987b` |
| `Audit.lean` | `2b78b1a030aefcb87057f9b1863f79dbb952367c2d3516dbf77702322eb09756` |
| `EW.lean` | `1894fef39a6fea4cbdc9e07b99a30b4178e9b248144574839dddfa2bbb8db719` |
| `GroupAudit.lean` | `f1453fa3d6508da12fc3c3065d4a09b4ac38b6347e8c91eca5a42884921ae985` |
| `Inspect.lean` | `6b99412b32c9b0124d235b040dbe83354e927fc50c379bfe29319a0ce5b8a9e4` |
| `lean-toolchain` | `32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e` |
| `lake-manifest.json` | `d72e8c0907d88ba1920616c070cff9b6cb490503bf9022979444b79c476e3df0` |
| `lakefile.toml` | `67928b7deece7b0d0d44aff8ecca8cfebcb6a8df8d0de1967ce357b4d7d617cf` |
| `verify.sh` | `78cd3008e344bc92b1a98735742364306cc9bdcf6d102376e3ec2988a57320e0` |

## Independent coordinator replay (December 27, 2026)

An independent clean-room rebuild on a separate Boat Linux x86-64 VM (`bx_qd32wk3k`, confirmed stopped) from the exact 111 source/build inputs passed `lake build` (6,719 jobs), strict standalone `Audit.lean`, `GroupAudit.lean`, and `Inspect.lean` (283 public constants, 0 project constants, 1,811 declarations checked), `lake env leanchecker -v EW Audit GroupAudit Inspect` (all 107 modules, 2m46s), and `lake env leanchecker --fresh -v Audit` (9m30s, exit 0).
