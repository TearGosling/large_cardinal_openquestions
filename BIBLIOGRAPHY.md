# Bibliography

Annotated bibliography of primary research papers, textbooks, preprints, and Prove2Me entries supporting our work on the Kunen inconsistency in $\mathrm{ZF}$ and neighboring large cardinal open questions. Local PDF copies of open-access papers are archived outside this Git repository at `/hdd/prove2me/research_papers/`.

---

## 1. Classical Foundations

### Reinhardt (1967)
- **Citation:** W. N. Reinhardt, *Topics in the Metamathematics of Set Theory*, Ph.D. dissertation, University of California, Berkeley, 1967.
- **What it offers:** Introduces Reinhardt cardinals as critical points of nontrivial elementary embeddings $j : V \to V$ of the universe of sets into itself.
- **How we use it:** Origin of the primary open problem ($\mathrm{ZF}(j)$ + nontrivial elementary $j : V \to V$).

### Erdős & Hajnal (1966)
- **Citation:** P. Erdős and A. Hajnal, *On a problem of B. Jónsson*, Bulletin de l'Académie Polonaise des Sciences, Série des Sciences Mathématiques, Astronomiques et Physiques 14 (1966), 19–23.
- **What it offers:** Proves in $\mathrm{ZFC}$ that every infinite cardinal $\kappa$ carries an $\omega$-Jónsson function $f : [\kappa]^\omega \to \kappa$ (every subset $A \subseteq \kappa$ of size $\kappa$ contains a countably infinite subset mapping to any prescribed value $b \in \kappa$).
- **How we use it:** The combinatorial engine of Kunen's original 1971 inconsistency proof. We formalized and proved the full universe-polymorphic theorem in Lean 4 (`LefebvreVariations.omega_jonsson_function_exists` and `_cof_omega`).

### Kunen (1971)
- **Citation:** K. Kunen, *Elementary embeddings and infinitary combinatorics*, Journal of Symbolic Logic 36(3) (1971), 407–413. DOI: `10.2307/2269948`.
- **What it offers:** Proves in $\mathrm{ZFC}$ (formalized in $\mathrm{KM}$ or $\mathrm{ZFC}(j)$) that there is no nontrivial elementary embedding $j : V \to V$, and in fact no nontrivial elementary $j : V_{\lambda+2} \to V_{\lambda+2}$. The original proof applies an Erdős–Hajnal $\omega$-Jónsson function on $\lambda = \kappa_\omega(j)$ to $j''\lambda$.
- **How we use it:** Establishes the ZFC upper boundary of the large cardinal hierarchy and isolates the exact uses of Choice (well-ordering $V_{\lambda+2}$, constructing $\omega$-Jónsson functions) that vanish in $\mathrm{ZF}$.

### Gaifman (1974)
- **Citation:** H. Gaifman, *Elementary embeddings of models of set-theory and certain subtheories*, in *Axiomatic Set Theory* (Proc. Sympos. Pure Math., Vol. XIII, Part II), AMS, 1974, pp. 33–101.
- **What it offers:** Proves in $\mathrm{ZF}$ (without Choice) that any cofinal $\Delta_0$-elementary embedding between models of $\mathrm{ZF}$ is automatically fully elementary, and characterizes $\Delta_0$-elementarity finitely via preservation of membership and the 12 Gödel set operations.
- **How we use it:** Directly formalized in `KunenZF.gaifman_elem_of_godel_cofinal` (`lean/Solutions/Sol_KunenZF_gaifman_elem_of_godel_cofinal.lean`). Provides a single first-order sentence expressing full elementarity of any definable class map inside $\mathrm{ZF}(j)$, which is the key engine behind Suzuki's theorem and any future definability arguments in $\mathrm{ZF}$.

### Solovay, Reinhardt & Kanamori (1978)
- **Citation:** R. M. Solovay, W. N. Reinhardt, and A. Kanamori, *Strong axioms of infinity and elementary embeddings*, Annals of Mathematical Logic 13(1) (1978), 73–116. DOI: `10.1016/0003-4843(78)90031-1`.
- **What it offers:** Introduces the rank-into-rank axioms $I_1, I_2, I_3$ sitting directly beneath Kunen's ZFC barrier at $V_{\lambda+2}$, and surveys the large cardinal hierarchy up to Kunen's theorem.
- **How we use it:** Supplies the ZFC consistency-strength calibration points ($I_3 < I_2 < I_1 < I_0$) against which choiceless rank-to-rank embeddings ($V_{\lambda+2} \to V_{\lambda+2}$, $V_{\lambda+3} \to V_{\lambda+3}$) are measured.

### Suzuki (1999)
- **Citation:** A. Suzuki, *No elementary embedding from $V$ into $V$ is definable from parameters*, Journal of Symbolic Logic 64(4) (1999), 1591–1594. DOI: `10.2307/2586799`.
- **What it offers:** Proves in $\mathrm{ZF}$ alone (no Choice) that no pure $\{\in\}$-formula $\delta(x, y, \vec{p})$ defines the graph of a nontrivial elementary embedding $j : V \to V$ from any set parameters $\vec{p}$.
- **How we use it:** Completed as Camp 1 (`KunenZF.suzuki_no_definable_reinhardt_nonempty`, `lean/Solutions/Sol_KunenZF_suzuki_no_definable_reinhardt_nonempty.lean`). Rules out definable-class Reinhardt embeddings and sharpens the open problem to non-definable amenable classes $j$ in $\mathrm{ZF}(j)$.

### Kanamori (2009) & Jech (2003)
- **Citation:** A. Kanamori, *The Higher Infinite: Large Cardinals in Set Theory from Their Beginnings* (2nd ed., Springer, 2009), Section 5 (pp. 44–56) and Section 23 (pp. 311–324); T. Jech, *Set Theory* (3rd Millennium ed., Springer, 2003), Chapters 8, 17, 23.
- **Local archive:** `/hdd/prove2me/research_papers/Kanamori A. The higher infinite.. Large cardinals in set theory from their beginnings (2ed., Springer, 2009)(ISBN 3540888667)(O)(561s)_MAa_.pdf`
- **What it offers:** Standard textbook presentations of elementary embeddings and critical points (Proposition 5.1, pp. 45–46), Keisler's construction of a $\kappa$-complete normal ultrafilter from $j : V \prec M$ (Theorem 5.6, pp. 49–50, and normality discussion, pp. 52–54), pointwise fixation of $V_\kappa$ (Proposition 5.7(a), p. 50), and Kunen's inconsistency theorem (Theorem 23.12, pp. 319–322, covering Kunen's $\omega$-Jónsson proof via Theorem 23.13, Woodin's stationary-splitting proof, Harada's proof, and Corollary 23.14 on $V_{\delta+2}$).
- **How we use it:** Woodin's stationary-splitting proof in Section 23 (p. 320) is the blueprint for Camp 2 (`KunenZF.ulam_stationary_split_succ` and `LefebvreVariations.kunen_inconsistency_zfc_nonempty`), and Section 5 (Proposition 5.1, Theorem 5.6, Proposition 5.7(a), pp. 52–54) plus Section 23 (pp. 319–320) anchor Camp 3a (`KunenZF_critical` and `KunenZF.reinhardt_critical_seq_measurable`).

---

## 2. Metamathematics, Generalizations, and Subtheories

### Hamkins (1999 / AML 2001)
- **Citation:** J. D. Hamkins, *The Wholeness Axioms and $V = \mathrm{HOD}$*, Archive for Mathematical Logic 40 (2001), 1–8. `arXiv:math/9902079` (Feb 1999).
- **Local archive:** `/hdd/prove2me/research_papers/Hamkins_1999_Wholeness_Axioms_HOD_math9902079.pdf`
- **What it offers:** Analyzes Paul Corazza's Wholeness Axioms ($\mathrm{WA}_0, \mathrm{WA}_n, \mathrm{WA}_\infty$) over pure $\{\in\}$-$\mathrm{ZFC}$, where $j : V \to V$ is elementary, Separation for $\{\in, j\}$-formulas is restricted to $\Sigma_n$ (full $\{\in, j\}$-Separation in $\mathrm{WA}_\infty$), and Replacement/Collection for $j$-formulas is completely omitted across the entire hierarchy. Cites Corazza's bounds ($\mathrm{ZFC} + \mathrm{WA}_\infty$ is consistent relative to $I_3$, and $\mathrm{ZFC} + \mathrm{WA}_\infty + V = \mathrm{HOD}$ is consistent relative to $I_1$). Proves $\mathrm{ZFC} + \mathrm{WA}_0$ is finitely axiomatizable, is not logically equivalent to any $\mathrm{WA}_n$ ($n \ge 1$) if consistent, and satisfies $\mathrm{Con}(\mathrm{ZFC} + \mathrm{WA}_0) \implies \mathrm{Con}(\mathrm{ZFC} + \mathrm{WA}_0 + V = \mathrm{HOD})$ (leaving $1 \le n \le \infty$ open).
- **How we use it:** Proves why `IsCollectionJ` (`j`-Collection) inside `KunenZF.ZFj` is mathematically essential, because full `IsSeparationJ` already holds in $\mathrm{ZFC} + \mathrm{WA}_\infty$ (consistent relative to $I_3$, and consistent with $V = \mathrm{HOD}$ relative to $I_1$).

### Hamkins, Kirmayer & Perlmutter (2012)
- **Citation:** J. D. Hamkins, G. Kirmayer, and N. L. Perlmutter, *Generalizations of the Kunen inconsistency*, Annals of Pure and Applied Logic 163(12) (2012), 1872–1890. `arXiv:1106.1951`.
- **Local archive:** `/hdd/prove2me/research_papers/HKP_2012_Generalizations_of_Kunen_inconsistency.pdf`
- **What it offers:** Unified metamathematical treatment of $\mathrm{ZF}(j)$, $\mathrm{ZFC}(j)$, $\mathrm{NBG}$, and $\mathrm{KM}$. Proves Lemma 4(2) (every nontrivial elementary $j : V \to V$ in $\mathrm{ZF}(j)$ moves an ordinal), rules out $j : V \to V[G]$, $j : V[G] \to V$, $j : V \to \mathrm{HOD}$, $j : \mathrm{HOD} \to V$, and parameter-definable $j : \mathrm{HOD} \to \mathrm{HOD}$ (Theorem 35, without Choice).
- **How we use it:** Source of our Base Camp 0 proof (`KunenZF.nontrivial_moves_ordinal_nonempty`) and of clean choiceless milestones such as Theorem 35 (no parameter-definable $j : \mathrm{HOD} \to \mathrm{HOD}$ in $\mathrm{ZF}$).

### Matthews (2020/2021)
- **Citation:** R. Matthews, *Taking Reinhardt's Power Away*, `arXiv:2009.01127` (2020/2021).
- **Local archive:** `/hdd/prove2me/research_papers/Matthews_2020_Taking_Reinhardts_power_away_2009.01127.pdf`
- **What it offers:** Studies nontrivial elementary $j : V \to V$ in $\mathrm{ZFC}^-$ (ZF without Power Set, with Collection and the Well-Ordering Principle). Proves $I_1$ is equivalent to an elementary $j : H_{\lambda^+} \to H_{\lambda^+}$ (Theorem 2.2, showing non-cofinal embeddings survive even in $(\mathrm{ZFC}^- + \mathrm{DC}_{<\mathrm{Ord}})_j$) and proves Suzuki's theorem for cofinal embeddings in $\mathrm{ZF}^-$ (Theorem 3.4). Refutes any nontrivial elementary $j : V \to V$ in $\mathrm{ZFC}^-_j$ whenever $\lambda^+ \in V$ with neither cofinality nor $V_{\mathrm{crit}(j)} \in V$ needed (Theorem 5.2, via Woodin stationary splitting), and refutes any nontrivial cofinal $\Sigma_0$-elementary $j : V \to V$ in $\mathrm{ZFC}^-_j$ if $V_{\mathrm{crit}(j)} \in V$ (Theorem 5.4) or in $(\mathrm{ZFC}^- + \mathrm{DC}_{<\mathrm{Ord}})_j$ (Corollary 6.8). Section 7 constructs pretame class symmetric submodels with amorphous-like proper classes where Collection and Power Set fail (Theorem 7.11).
- **How we use it:** Isolates the exact roles of Power Set, Collection, Well-Ordering, and cofinality in Kunen-style contradictions (Power Set supplies cofinality, $V_\kappa \in V$, and $\lambda^+ \in V$, while AC drives Solovay splitting in Theorem 5.2).

---

## 3. Choiceless Large Cardinals and Modern Frontier (2019–2026)

### Bagaria, Koellner & Woodin (2019)
- **Citation:** J. Bagaria, P. Koellner, and W. H. Woodin, *Large cardinals beyond choice*, Bulletin of Symbolic Logic 25(3) (2019), 283–318. DOI: `10.1017/bsl.2019.40`.
- **What it offers:** Charts the choiceless hierarchy above Kunen's ZFC barrier: Reinhardt, super-Reinhardt, totally Reinhardt, proto-Berkeley, Berkeley, and club Berkeley cardinals. Analyzes their interaction with fragments of $\mathrm{DC}$ and Woodin's $\mathrm{HOD}$ Dichotomy.
- **How we use it:** The roadmap for choiceless large cardinals beyond Reinhardt and a direct source of open reflection questions (such as whether super-Reinhardt cardinals reflect Reinhardt cardinals).

### Schlutzenberg (2020a / APAL 2022)
- **Citation:** F. Schlutzenberg, *Reinhardt cardinals and iterates of $V$*, Annals of Pure and Applied Logic 173 (2022). `arXiv:2002.01215v4`.
- **Local archive:** `/hdd/prove2me/research_papers/Schlutzenberg_2020_Reinhardt_iterates_V_2002.01215.pdf`
- **What it offers:** Develops linear iterates $M_\alpha = (N_\alpha, j_\alpha)$ of $(V, j) \models \mathrm{ZFR}$ in pure `ZF(j)` (zero Choice, zero DC), proving every $M_\alpha$ is wellfounded and satisfies $\mathrm{ZFR}$ (Lemma 3.3). Proves $\mathrm{HOD} \subseteq \mathrm{Hull}^V(N_\omega) = \mathrm{Hull}^{(V, M_\omega)}(N_\omega) = N_\omega$, $\lambda$ is $N_\omega$-Berkeley in $V$, and $(\lambda^+)^{N_\omega} < \lambda^+$ (Theorem 3.7). Proves every set in $V$ is set-generic over $M_\tau$ for all $\tau \in \mathrm{OR}$ via choice-free Schindler coding (Lemma 3.9, Theorem 3.14, numbered Theorem 3.15 in APAL 2022), making $\kappa = \operatorname{crit}(j)$ $V_\kappa$-preserving-virtually Berkeley (Corollary 3.16), yet no infinite iterate $N_\tau$ ($\tau \ge \omega$) is a set-ground of $V$ and $i_{\xi\tau} \upharpoonright \kappa_{\xi+\omega} \notin N_\tau$ for $\xi + \omega \le \tau$ (Theorem 3.19, using choice-free Lemma 2.2 and $\mathrm{ZF}_2$ Theorem 2.3). Proves $V \ne \mathrm{Hull}^{(V, M_\omega)}(N_\omega \cup X)$ and neither $j \upharpoonright \mathrm{OR}$ nor $i_{0\omega} \upharpoonright \mathrm{OR}$ is definable over $(V, M_\omega)$ from parameters (Theorem 3.21), yielding $V \ne \mathrm{HOD}(X)$ (Remark 3.22, also noting Goldberg–Usuba that AC is not set-forceable over $V$). Analyzes limit intersections $J_\tau = \bigcap_{\xi<\tau} N_\xi$ (Theorem 3.18) and the class intersection $J = \bigcap_{\alpha \in \mathrm{OR}} N_\alpha$, showing $j \upharpoonright V_{\kappa_\omega}^J$ is not set-generic over $J$ and $\mathrm{HOD} \not\subseteq J$ (Theorem 3.25). Section 4 studies downward preservation under small forcing (Theorems 4.4–4.8, Question 4.1) and states Conjecture 4.10 ($\mathrm{ZFR} + \mathrm{DC}$ has strictly stronger consistency strength than $\mathrm{ZFR}$).
- **How we use it:** Supplies purely choiceless structural theorems about $(V, j)$ and its iterates, closes off naive set-ground / $\mathrm{HOD}(X)$ / $J$-intersection refutations (`M7`), and admits a satisfaction-free Lean 4 formalization of $N_\omega(\beta)$ via set recursion and Mostowski collapse.

### Schlutzenberg (2020b)
- **Citation:** F. Schlutzenberg, *A weak reflection of Reinhardt by super Reinhardt cardinals*, `arXiv:2005.11111` (2020).
- **Local archive:** `/hdd/prove2me/research_papers/Schlutzenberg_2020_Weak_reflection_super_Reinhardt_2005.11111.pdf`
- **What it offers:** Proves in pure $\mathrm{ZF}$ that for any limit $\delta$ and elementary $j : V_\delta \to V_\delta$, every ordinal $\alpha < \delta$ is fixed by some iterate $j^n$ (Lemma 1.3). Proves for any countable $M = (N, \mathcal{P}) \models \mathrm{ZF}_2 + \text{"}\kappa\text{ is super Reinhardt"}$ (both $N$ and $\mathcal{P}$ countable) that there is a set $X \subseteq \kappa$ in $N$ of size $\kappa$ in $N$ such that every $\mu \in X$ has an external $j$ (not necessarily in $\mathcal{P}$) with $(N, j) \models \mathrm{ZFR}$ and $\operatorname{crit}(j) = \mu$ (Theorem 1.1), partially answering BKW Question 2.
- **How we use it:** Supplies a 10-line pure-$\mathrm{ZF}$ iterate fixed-point lemma (Lemma 1.3) and a template for building external $\mathrm{ZFR}$ embeddings over countable models.

### Schlutzenberg (2020c / JML 2025, Hausdorff Medal 2026)
- **Citation:** F. Schlutzenberg, *On the consistency of $\mathrm{ZF}$ with an elementary embedding from $V_{\lambda+2}$ into $V_{\lambda+2}$*, Journal of Mathematical Logic 25 (2025). DOI: `10.1142/S0219061324500132`. `arXiv:2006.01077`.
- **Local archive:** `/hdd/prove2me/research_papers/Schlutzenberg_2020_ZF_V_lambda_plus_2_2006.01077.pdf`
- **What it offers:** Proves from $\mathrm{ZF} + I_{0,\lambda}$ ($\lambda$ even) that there is a proper-class transitive inner model $M \supseteq V_{\lambda+1}$ satisfying $\mathrm{ZF} + I_{0,\lambda} + \exists k : V_{\lambda+2} \prec V_{\lambda+2}$, preserving $\lambda\text{-DC}$ when $\lambda$ is a limit ordinal. Hence $\mathrm{ZFC} + I_0$ is equiconsistent with $\mathrm{ZF} + \lambda\text{-DC} + \exists k : V_{\lambda+2} \prec V_{\lambda+2}$.
- **How we use it:** The single sharpest no-go barrier for any proof of Kunen's inconsistency in $\mathrm{ZF}$: no argument operating solely inside $V_{\lambda+2}$ (even with $\lambda\text{-DC}$) can yield a contradiction unless $\mathrm{ZFC} + I_0$ is inconsistent!

### Goldberg (2020)
- **Citation:** G. Goldberg, *Even ordinals and the Kunen inconsistency*, `arXiv:2006.01084` (2020/2021).
- **Local archive:** `/hdd/prove2me/research_papers/Goldberg_2020_Even_ordinals_Kunen_2006.01084.pdf`
- **What it offers:** Develops even/odd periodicity, ultrafilter structure via a weak Ultrapower Axiom, and consistency strengths beyond $V_{\lambda+2}$. Proves via a direct $\omega$-club intersection without forcing or `HOD` (Theorem 3.32) that $\Sigma_1$-elementary $V_{\epsilon+3} \to V_{\epsilon+3}$ ($\epsilon$ even) rules out any surjection sequence $\langle f_\alpha : V_{\epsilon+1} \twoheadrightarrow \alpha \mid \alpha < \theta_{\epsilon+2} \rangle$. Proves via a generalized Woodin Coding Lemma (Theorem 4.12, Corollary 4.13) that if $\epsilon$ is even, $j : V_{\epsilon+2} \to V_{\epsilon+2}$, $\kappa_\omega(j)\text{-DC}$ holds, and $\mathcal{H}_{\epsilon+2}$ satisfies the Collection Principle, then $V_{\epsilon+1} \twoheadrightarrow \mathcal{P}(\alpha)$ for $\alpha < \theta_{\epsilon+2}$ and $\theta_{\epsilon+2}$ is a strong limit cardinal (yielding a new proof of Kunen's ZFC theorem, since AC makes $\theta_{\epsilon+2} = |V_{\epsilon+1}|^+$ a successor cardinal). Proves $\lambda^+$-strong compactness of $\lambda^+$ under $\mathrm{ZF}(j) + \lambda\text{-DC}$ via the Ketonen order (body Theorem 5.23, p. 44, numbered Theorem 5.24 in the introduction, p. 4). Section 6 maps the consistency staircase. Over pure `ZF`, $\Sigma_1$-$V_{\lambda+2}$ and elementary $V_{\lambda+2}$ are equiconsistent with $\mathrm{ZF} + I_0$ (Theorem 6.8), while $\Sigma_1$-$V_{\lambda+3}$ gives $A^\#$ for all $A \subseteq V_{\lambda+1}$ and $\mathrm{Con}(\mathrm{ZF} + V_{\lambda+2} \to V_{\lambda+2})$ (Corollary 6.11, Theorem 6.12). Over $\mathrm{ZF} + \mathrm{DC}_{V_{\lambda+1}}$ (hence $\mathrm{ZF} + \mathrm{DC}$), $\Sigma_1$-$V_{\lambda+3}$ implies $\mathrm{Con}(\mathrm{ZFC} + I_0)$ (Theorems 6.16 and 6.19), and $\mathrm{ZF} + \mathrm{DC} + (V_{\lambda+2} \to V_{\lambda+2})$ is equiconsistent with $\mathrm{ZFC} + I_0$ (Theorem 6.20), while whether pure `ZF(j)` without DC implies $\mathrm{Con}(\mathrm{ZFC} + I_0)$ stays open (Question 6.4, p. 47).
- **How we use it:** Gives the exact `ZF` / $\mathrm{DC}_{V_{\lambda+1}}$ / $\mathrm{DC}$ consistency staircase, an alternative Coding-Lemma proof of Kunen in $\mathrm{ZFC}$, and Theorem 3.32 as our cleanest Lean 4 Camp 3 target crossing the $\Sigma_1$-$V_{\lambda+3}$ barrier.

### Goldberg & Schlutzenberg (2020 / JEMS 2024)
- **Citation:** G. Goldberg and F. Schlutzenberg, *Periodicity in the cumulative hierarchy*, Journal of the European Mathematical Society (2024). `arXiv:2006.01103`.
- **Local archive:** `/hdd/prove2me/research_papers/Goldberg_Schlutzenberg_2020_Periodicity_cumulative_hierarchy_2006.01103.pdf`
- **What it offers:** Proves in $\mathrm{ZF}$ (Theorem 1.1) that a nontrivial fully elementary $j : V_\alpha \to V_\alpha$ is definable from parameters over $V_\alpha$ if and only if $\alpha$ is odd (and when $\alpha$ is odd, uniformly from $j''V_{\alpha-1}$, never from a parameter in $V_{\alpha-1}$). Under a Reinhardt cardinal, every $\alpha \ge \kappa_\omega(j)$ admits an elementary $j_\alpha : V_\alpha \to V_\alpha$, making the cumulative hierarchy eventually periodic of period 2.
- **How we use it:** Generalizes Suzuki's definability theorem to every even rank $V_\epsilon$ and defines the canonical extension $j^+$ from even to odd ranks. Prime candidate for Camp 3 formalization in $\mathrm{ZF}(j)$.

### Goldberg (2021a)
- **Citation:** G. Goldberg, *Measurable cardinals and choiceless axioms*, `arXiv:2106.05916` (2021).
- **Local archive:** `/hdd/prove2me/research_papers/Goldberg_2021_Measurable_choiceless_axioms_2106.05916.pdf`
- **What it offers:** Works in pure $\mathrm{ZF}(j)$ (no $\mathrm{DC}$ assumed!) to prove: a proper class of regular cardinals (Theorem 2.20), the Wellordered Collection Lemma (Theorem 2.24), $\kappa$-completeness of the club filter on sufficiently large regular $\delta$ (Theorem 3.3), a club class of cardinals $\kappa$ where $\kappa$ or $\kappa^+$ is measurable (Theorem 3.13), almost-linearity of the Ketonen order up to $\kappa_\omega(j)$ (Theorem 4.7), decomposition of every thin stationary set into at most $\kappa_\omega(j)$ club-filter atoms (Theorem 4.11), and a club class of cardinals $\kappa$ where every $\kappa$-complete filter on an ordinal extends to a $\kappa$-complete ultrafilter (Theorem 4.14).
- **How we use it:** Currently the strongest toolkit in pure $\mathrm{ZF}(j)$ without any Choice or $\mathrm{DC}$. Theorem 4.11 explains mathematically why Ulam stationary splitting fails in $\mathrm{ZF}(j)$, while Wellordered Collection + Ketonen order provide genuine choiceless combinatorial leverage.

### Goldberg (2021b)
- **Citation:** G. Goldberg, *Reinhardt cardinals in inner models*, `arXiv:2107.13119` (2021).
- **Local archive:** `/hdd/prove2me/research_papers/Goldberg_2021_Reinhardt_inner_models_2107.13119.pdf`
- **What it offers:** Works in $\mathrm{NBG}$ without $\mathrm{AC}$. Proves via an 18-line transfinite-recursion argument (Lemma 2.1) that if there is a weakly Reinhardt cardinal ($j : V \to M$ with $j \upharpoonright \mathcal{P}(\alpha) \in M$ for all ordinals $\alpha$), then for all sufficiently large cardinals $\nu$ and all ordinals $\alpha$, the set $\beta_\nu(\alpha)$ of $\nu$-complete ultrafilters on $\alpha$ can be well-ordered. Deduces that a proper class of weakly Reinhardt cardinals (including ultrafilter Reinhardt cardinals, Proposition 2.3) yields a proper class of Reinhardt cardinals in $(N_\nu, \mathcal{C}) \models \mathrm{NBG}$ where $N_\nu = L(\mathcal{P}(\beta_\nu(\mathrm{Ord})))$ (Theorem 2.2), an inner model where every set is constructible from a well-ordered sequence of ordinal ultrafilters (Proposition 2.4), and consistency with $V = L(\mathcal{P}(\mathcal{P}(\mathrm{Ord})))$ (Corollary 2.5). For a single Reinhardt cardinal, states Theorem 2.6 giving a Reinhardt cardinal in $N_\nu(V_{\nu+1})$ and leaves single weakly Reinhardt vs. single Reinhardt equiconsistency open (Question 3.1).
- **How we use it:** Reduces the consistency of a proper class of Reinhardt cardinals in $\mathrm{NBG}$ to weakly Reinhardt embeddings $j : V \to M$, and yields Lemma 2.1 as a compact, satisfaction-free Lean 4 Camp 3d target in pure `ZF(j)`.

### Goldberg (2022)
- **Citation:** G. Goldberg, *Choiceless cardinals and the continuum problem*, `arXiv:2201.11557` (2022).
- **Local archive:** `/hdd/prove2me/research_papers/Goldberg_2022_Choiceless_cardinals_continuum_2201.11557.pdf`
- **What it offers:** Proves in pure $\mathrm{ZF}(j)$ that for all sufficiently large limit ordinals $\gamma$ and all $n < \omega$, the Lindenbaum number $\theta_{\gamma+2n}$ is a strong limit cardinal while $\theta_{\gamma+2n+1} \le^* \mathcal{P}(\theta_{\gamma+2n})$ (Theorems 8.3 and 9.3). Also proves that an elementary $j : V_{\epsilon+3} \to V_{\epsilon+3}$ ($\epsilon$ even) implies $\aleph(V_{\epsilon+2}) = \theta_{\epsilon+2}$ (Theorem 5.1), using strong undefinability of $j[\theta_\epsilon]$ (Theorem 3.3) and Vopěnka forcing (`Lemma 3.5`).
- **How we use it:** Removes the $\lambda\text{-DC}$ and Collection hypotheses of Goldberg (2020) for full Reinhardt embeddings and gives pure cardinal-arithmetic consequences of $j : V \to V$ that require no metamathematical vocabulary.

### Schlutzenberg (2024)
- **Citation:** F. Schlutzenberg, *Mice with Woodin cardinals from a Reinhardt*, `arXiv:2402.04065` (2024).
- **Local archive:** `/hdd/prove2me/research_papers/Schlutzenberg_2024_Mice_Woodin_from_Reinhardt_2402.04065.pdf`
- **What it offers:** Proves in pure $\mathrm{ZF}(j)$ (zero Choice, zero DC) that a Reinhardt cardinal implies $M_n^\#(X)$ exists and is fully `(0, OR, OR)*`-iterable above $X$ for every transitive set $X$ and every $n < \omega$ (Theorem 1.1 / Theorem 4.1 via Fact 3.1), and Projective Determinacy holds in every set-generic extension (Corollary 1.2). Section 2 gives a self-contained choice-free Vopěnka proof ($\mathrm{HOD}_{\{x\}}$ is set-generic over $\mathrm{HOD}$, Lemma 2.4) and proves $j \upharpoonright \mathrm{Ord}$ is never amenable to $\mathrm{HOD}(X)$ (Lemma 2.5) or to $N_\omega[A]$ (Lemma 2.6). The main core-model induction runs inside ZFC collapse models $\mathrm{HOD}(V_\eta)[g]$ below one Woodin cardinal above $M_n^\#$, using Lemma 2.6 only to prove nontriviality of extender factor maps and depending on Goldberg (2021/2024) Theorem 3.14 for $V$-regularity of $\Omega$ (Footnote 1). Direct choiceless core model theory stays open (Footnote 4).
- **How we use it:** Connects $\mathrm{ZF}(j)$ to inner model theory ($M_n^\#$), gives clean non-amenability lemmas over $\mathrm{HOD}(X)$ and $N_\omega[A]$, and shows why finite-stage $M_n^\#$ comparison does not directly refute `ZFR`.

### Mohammd (2024/2025)
- **Citation:** M. S. Mohammd, *Berkeley Cardinals and Vopěnka's Principle*, `arXiv:2404.10455v2` (May 2025).
- **Local archive:** `/hdd/prove2me/research_papers/Mohammd_2024_Berkeley_Vopenka_2404.10455.pdf`
- **What it offers:** Introduces $n$-choiceless supercompact and extendible cardinals in pure $\mathrm{ZF}$, proves their equivalence for $n \ge 1$ (Theorem 2.8), and characterizes $\mathrm{VP}(\Pi_{n+1}(\mathrm{OR}))$ and $\mathrm{VP}(\mathbf{\Pi}_{n+1})$ via a proper class of $n$-choiceless extendibles (Theorem 3.1). Characterizes Berkeley and rank-Berkeley cardinals via restricted Vopěnka's Principle $\mathbf{VP}^\omega$ and $\mathrm{VP}^\omega(\mathrm{OR})$ (Theorems 5.2, 5.8, 5.13, 5.14) and proves Proposition 4.8 (least $\zeta$-proto rank-Berkeley is rank-Berkeley, using Schlutzenberg `2005.11111` Lemma 1.3). Proves that $\mathrm{ZF}$ plus unboundedly many rank-Berkeley cardinals is equiconsistent with both $\mathrm{ZF} + \mathbf{VP} + \text{"no } C^{(0)}\text{-extendible cardinal"}$ (Corollary 6.8) and $\mathrm{ZF} + \mathbf{VP} + \text{"}\mathrm{OR}\text{ is not Mahlo"}$ (Corollary 6.11).
- **How we use it:** Corollaries 6.8 and 6.11 directly strengthen `M9` in `DEAD_ENDS.md`, showing that even a proper class of rank-Berkeley cardinals plus full Vopěnka's Principle cannot prove a single $C^{(0)}$-extendible cardinal or Mahloness of $\mathrm{OR}$.

### Mohammd (2025)
- **Citation:** M. S. Mohammd, *Reinhardt Cardinals and Eventually Dominating Functions*, `arXiv:2505.00637` (2025).
- **Local archive:** `/hdd/prove2me/research_papers/Mohammd_2025_Reinhardt_eventually_dominating_2505.00637.pdf`
- **What it offers:** Proves in pure $\mathrm{ZF}(j)$ that for any regular cardinal $\delta > \mathrm{crit}(j)$ with $j(\delta) = \delta$, no function $g : \delta \to \delta$ in $\mathrm{ran}(j)$ eventually dominates $j \upharpoonright \delta$ (Theorem 2.2, proved in our Camp 3b!). Introduces root closure $A(j \upharpoonright V_\delta)$ and $(j, \delta)$-small sets, proves no $(j, \delta)$-small set exists in $\mathrm{ZF}(j)$ (Theorem 3.10, which generalizes satisfaction-free to $X \subseteq {}^{\delta}\delta$), refines Goldberg's almost-supercompact regularity dichotomy (Theorem 4.10), and obtains a new proof of Kunen's ZFC theorem by building a $(j, \eta^+)$-small set under AC (Theorem 5.3, whose choice-free core gives $\mathcal{E}_\eta \not\le^* \eta^+$ in `ZF(j)`).
- **How we use it:** Theorem 2.2 is our verified Camp 3b milestone, satisfaction-free Theorem 3.10 is a short Camp 3d follow-up, and the audited collapse of Lemmas 5.1 and 5.2 in `ZF(j)` is logged as `M8` in `DEAD_ENDS.md`.

### Goldberg & Hou (2025) and Goldberg (2025 Slides)
- **Citation:** G. Goldberg (joint with N.-C. Hou), *Atomicity and splitting above a Reinhardt cardinal* (*More periodicity from Reinhardt cardinals*, UC Berkeley, June 24, 2025, `https://math.berkeley.edu/~goldberg/Slides/AtomicitySplittingReinhardt.pdf`), and G. Goldberg, *Choiceless cardinals* (UC Berkeley slides, July 18, 2025, `https://math.berkeley.edu/~goldberg/Slides/ChoicelessCardinals.pdf`).
- **Local archive:** `/hdd/prove2me/research_papers/Goldberg_Hou_2025_AtomicitySplittingReinhardt_slides.pdf` and `/hdd/prove2me/research_papers/Goldberg_ChoicelessCardinals_slides.pdf`
- **What it offers:** Proves in pure $\mathrm{ZF}$ (Theorem 1.1 / 5.1, exposited under rank Berkeley $\lambda + \mathrm{DC}_\lambda$ via Martin's odd-order periodicity $\mathcal{E}_n(V_\kappa) = \mathcal{E}_{n+1}(V_\kappa)$ in Theorem 5.2) that for any totally indescribable $\kappa$ with a nontrivial elementary $V_\kappa \to V_\kappa$, the $\Pi^1_n$-indescribable ideal $F_n^*(\kappa)$ is atomic when $n$ is even (Theorem 5.8) and atomless when $n$ is odd (Theorem 5.5). Deduces the $\Sigma^1_n(V_{\kappa+1})$ separation property for all odd $n$ (Corollary 1.2 / Theorem 5.9). Notes that if $\kappa$ is $\Pi^1_1$-indescribable then $V_\kappa \models \text{rank Berkeley} \iff V_\kappa \models \text{Reinhardt}$ (Exercise 2), poses Questions 5.11–5.13 and AD Conjecture 5.14, while the July 2025 slides state the conjecture $\Theta(V_{\alpha+1}) = \Theta(V_\alpha)^+$ for all sufficiently large odd $\alpha$ (Slide 23).
- **How we use it:** Extends the even/odd periodicity mechanism of Strategy Family 2 to second-order indescribability ideals and documents why $\Pi^1_1$-indescribable cardinals above $\lambda$ exceed `ZF(j)` in consistency strength.

---

## 4. HOD Conjecture, Exacting Cardinals, $\Omega$-Logic, and SCH

### Bagaria, Castells & Larson (2006)
- **Citation:** J. Bagaria, N. Castells, and P. Larson, *An $\Omega$-logic primer*, in *Set Theory* (Trends in Mathematics, Birkhäuser, 2006), pp. 1–28. DOI: `10.1007/3-7643-7692-9_1`. Online: `https://paulblarson.github.io/omegalogicmaster5.pdf`.
- **Local archive:** `/hdd/prove2me/research_papers/Bagaria_Castells_Larson_2006_Omega_logic_primer.pdf`
- **What it offers:** Expository development of Woodin's $\Omega$-logic ($\models_\Omega$, $\vdash_\Omega$, universally Baire sets, strong $A$-closure, Soundness Theorem 3.3, Facts 3.4 and 3.9, and the $\Omega$-conjecture).
- **How we use it:** Primary source for auditing the Prove2Me `OmegaLogic` suite (`OmegaLogic.omega_conjecture`, `omega_soundness`, `soundness_iff`, `completeness_iff`). Directly confirmed the formalization bug in `Def_OmegaLogic_Provability.UniversallyBaire` (Proposition 2.2 requires $\mathbb{R}$ or $2^\omega$, not Baire space $\omega^\omega$).

### Aguilera, Bagaria & Lücke (2024/2025)
- **Citation:** J. P. Aguilera, J. Bagaria, and P. Lücke, *Large cardinals, structural reflection, and the HOD Conjecture*, `arXiv:2411.11568` (2024/2025).
- **Local archive:** `/hdd/prove2me/research_papers/Aguilera_Bagaria_Lucke_2024_Exacting_HOD_2411.11568.pdf`
- **What it offers:** Introduces exacting and ultraexacting cardinals (ZFC analogues of rank-Berkeley cardinals). Proves ZFC plus an ultraexacting cardinal is consistent relative to a single $I_0$ embedding (Theorem C, p. 5, Corollary 3.31, p. 28), while in the reverse direction ZFC plus an ultraexacting cardinal $\lambda$ and $V_{\lambda+1}^\#$ proves $\mathrm{Con}(\mathrm{ZFC} + \text{proper class of } I_0 \text{ embeddings})$ (Theorem D, p. 5, Theorem 3.26, p. 25). Also shows ultraexacting cardinals imply $V \ne \mathrm{HOD}$, above an extendible cardinal imply the "$V$ is far from $\mathrm{HOD}$" side of Woodin's HOD Dichotomy, and gives the proof sketch of Woodin's homogeneous class forcing $\mathbb{Q}$ (Theorem 6.6, pp. 36–37).
- **How we use it:** Bridges rank-Berkeley choiceless axioms with ZFC large cardinals and documents why Woodin's class forcing $\mathbb{Q}$ requires cofinal strongly inaccessibles and genuine extendibles (`M9` in `DEAD_ENDS.md`).

### Goldberg & Blue (2026)
- **Citation:** G. Goldberg (joint with D. Blue), *Consistency beyond the Kunen inconsistency*, UC Berkeley notes, July 1, 2026. Online: `https://math.berkeley.edu/~goldberg/Slides/CoverExact.pdf`.
- **Local archive:** `/hdd/prove2me/research_papers/Goldberg_2026_CoverExact_slides.pdf`
- **What it offers:** States Woodin's conditional refutation (Theorem 1.3): in $\mathrm{ZF}$, the HOD Conjecture plus a proper class of extendible cardinals implies there is no elementary $j : V \to V$. Introduces cover exacting cardinals, showing ZFC plus a cover exacting cardinal is consistent relative to $I_2$ (Theorem 3.5), yet a cover exacting cardinal cannot exist above an extendible cardinal (Theorem 3.6). Also introduces homogeneously Berkeley cardinals (Definition 2.12, Proposition 2.13) and poses Problem 5.1 (refute them in $\mathrm{ZF}$), now subsumed by `hzyhhzy` (Dec 2026).
- **How we use it:** Establishes both the strongest known conditional refutation of Reinhardt cardinals in $\mathrm{ZF}$ and the origin of our Probe B-2 / B-3 studies on homogeneously Berkeley and bare rank-only $(\omega\text{-HB})$ principles.

### Poveda (2026)
- **Citation:** A. Poveda, *The failure of the Ultimate-$L$ conjecture*, `arXiv:2612.36019v1` (Dec 21, 2026, CUNEF Universidad, 18 pp., explicitly states no AI use).
- **Local archive:** `/hdd/prove2me/research_papers/Poveda_2026_Failure_Ultimate_L_2612.36019.pdf`
- **What it offers:** Brand-new December 2026 preprint (pending full community verification). Proves $\Pi_2$-maximality linking stationary towers $\mathbb{P}_{<\delta}$ and $\mathbb{Q}_{<\delta}$ at a supercompact $\delta$ to $\delta$-directed-closed (resp. $\omega_1$-directed-closed) forcing (Theorem 2.1), via a new Covering Lemma (Lemma 2.12) and generic ultrapower isomorphism $\mathrm{Ult}(M, G) \cong \sigma(M)$ yielding $\mathcal{X}[G]_{\lambda^{++}} = V[H]_{\lambda^{++}}$ (Lemma 2.17). Derives Tower Sealing $\Vdash_{\mathbb{P}} j(\check{\Gamma}_\infty) = \Gamma_\infty^{\dot{J}}$ from a supercompact and a proper class of Woodin cardinals (Theorem 3.4), proves $\Gamma_\infty = L(\mathbb{R}, \Gamma_\infty) \cap \mathcal{P}(\mathbb{R})$ (Theorem 3.7), shows $V = \mathrm{Ultimate}\text{-}L$ rules out supercompact cardinals (Corollary 3.8), and refutes Woodin's Ultimate-$L$ Conjecture (Corollary 3.9). Does not mention Reinhardt, Kunen, Berkeley, $I_0$, or $\Omega$-logic directly.
- **How we use it:** Closes off the Ultimate-$L$ program as a ZFC inner-model route toward resolving large-cardinal questions above supercompacts (pending peer verification) and supplies new stationary-tower forcing tools (Lemmas 2.12 and 2.17).

### Berkeley Inner Model Theory Group (2026)
- **Citation:** Berkeley Inner Model Theory Group (written by G. Goldberg, with AI statement noting conversations with GPT-6.3 Astra and an AI audit by E. Glazer), *A canonical model of set theory*, Dec 28, 2026, 20 pp. Online: `https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf`.
- **Local archive:** `/hdd/prove2me/research_papers/BerkeleyIMT_2026_Canonical_model_of_set_theory.pdf`
- **What it offers:** Brand-new December 2026 preprint (pending full community verification). Building on Blue–Larson–Sargsyan's Nairian models (`arXiv:2501.18958`) and Poveda's forcing (`arXiv:2612.36019`, Theorem 2.17), defines $\kappa$-canonical functions and sets of ordinals via the Galvin–Hajnal order (Definition 2.1) and constructs the inner model $N = \bigcup_{\eta \in \mathrm{Ord}} L(C_\eta)[\vec{F}_\eta]$ (Definition 2.2). Proves Invariance (Theorem 2.3), forcing invariance of $\mathrm{Th}(N)$ (Theorem 2.5), $C_\eta = \mathcal{P}(\eta) \cap N$ (Theorem 2.7), supercompactness of $\omega_1$ in $N$ (Theorem 2.8, Corollary 2.9), $N \models \mathrm{AD}_{\mathbb{R}}$ (Theorem 2.10, Corollary 2.11), generalized sealing $C_\eta^M = C_\eta^{V[G]}$ (Theorem 2.30), weak extender model status with $\delta$-cover and $\delta$-approximation at extendibles (Theorem 3.7), downwards absoluteness of traditional large cardinals above the first extendible (Theorems 3.9–3.10), measurability of every regular uncountable cardinal in $N$ via the $\omega$-club filter (Proposition 3.12), $(\lambda^+)^N = \lambda^+$ at singular limits of extendibles (Proposition 3.13), and a refutation of the HOD Conjecture from $\mathrm{ZFC}$ plus a proper class of extendible cardinals (Theorem 3.11, forcing a ZFC model $W$ via Woodin's weakly homogeneous collapse iteration and cutting at a supercompact). Does not mention Reinhardt, Kunen, Berkeley, $I_0$, or $\Omega$-logic directly.
- **How we use it:** Updates `M9` in `DEAD_ENDS.md`: the HOD-Conjecture hypothesis of Woodin Theorem 1.3 is no longer merely open, it is actively refuted under $\mathrm{ZFC}$ plus a proper class of extendibles (pending peer verification). Also demonstrates a canonical, universal choiceless ($\mathrm{AD}_{\mathbb{R}}$) inner model accommodating arbitrarily strong traditional large cardinals.

### Andretta & Dimonte (2017)
- **Citation:** A. Andretta and V. Dimonte, *The iterability hierarchy above $I_3$*, `arXiv:1712.03877` (2017).
- **What it offers:** Develops the fine iterability hierarchy between $I_3$ and $I_2$, showing that even fully iterable $I_3$ sits strictly below $I_2$ (Theorem 4.1) and extracting cofinally many $I_3$-cardinals inside direct-limit models via tree reflection (Claim 4.2, Lemma 3.7, Proposition 3.8).
- **How we use it:** Provides the sharp upper calibration for our Probe B-1 direct-limit extraction: an $\omega$-iterable $I_3$-embedding already yields a transitive $\mathrm{ZFC}$ model $W^*$ with an amenable external self-embedding $k : W^* \prec W^*$ and no internally $\omega$-iterable $I_3$-cardinal.

### Glazer & GPT-6.3 Astra (2026, Unverified AI Manuscript)
- **Citation:** E. Glazer (AI-generated manuscript by GPT-6.3 Astra), *Dependent choice and Reinhardt embeddings* (`reinhardt-dc-v1.0.0`, Dec 16, 2026). Online: `https://github.com/elliotglazer/astra-6-3-math/tree/reinhardt-dc-v1.0.0/reinhardt-dc`.
- **What it offers:** Un-peer-reviewed, unformalized AI-generated manuscript (its own `RELEASE.md` explicitly notes no independent referee report or formal verification) claiming that $\mathrm{ZFR} + \mathrm{DC}$ is arithmetically conservative over $\mathrm{ZFR}$ via a Boolean-valued / projection-site construction, which would yield $\mathrm{PA} \vdash \mathrm{Con}(\mathrm{ZFR}) \leftrightarrow \mathrm{Con}(\mathrm{ZFR} + \mathrm{DC})$ (refuting Schlutzenberg Conjecture 4.10) and $\mathrm{ZFR} \vdash \mathrm{Con}(\mathrm{ZFC} + I_0)$ (answering Goldberg Question 6.4). Appendices D–G develop a choice-forcing iteration and ground-model master-condition invariant `(MC)` closely paralleling our Probe B-1 approach, while `RESEARCH.md` flags `§4`, `§6`, and `Lemma F.1` as key spots needing independent verification. None of the 27 projects in `elliotglazer/astra-6-3-math` address homogeneously Berkeley cardinals (`CoverExact.pdf` Problem 5.1).
- **How we use it:** Critical prior-art record for Probe B-1 (`STATE.md` and `METHODS.md`) and a reminder never to claim novelty on Goldberg Question 6.4 without auditing or surpassing this December 2026 manuscript.

### hzyhhzy (2026, Lean-Verified Research Repository)
- **Citation:** hzyhhzy, *Two embeddings and a countable test against proto-Berkeley cardinals* (`No-Berkeley.md`, `Single-fragment.md`, `Verify.lean`), Dec 2026 (announced on MathOverflow `#520013` on Dec 26, 2026, favorably checked by Andreas Lietz as "correct and shockingly elementary", not yet peer-reviewed in a journal). Online: `https://github.com/hzyhhzy/large-cardinal-research`.
- **What it offers:** Proves in pure $\mathrm{ZF}$ (zero Choice, zero $\mathrm{DC}$, formalized in Lean 4 as `Bk.zf_proves_no_proto` and `Bk.ModelsZFAxioms.no_proto`) that there is no proto-Berkeley cardinal, immediately refuting Berkeley, club Berkeley, and homogeneously Berkeley cardinals (resolving Goldberg–Blue `CoverExact.pdf` Problem 5.1). Extracts two embeddings $d, e$ agreeing below $\delta$ with $d(h) = k < L = e(h)$, constructs an absolute local Ketonen rank $\rho_k \in V_L$ over explicitly well-ordered quotients $\mathcal{W}_\alpha$, calibrates a countable ultrafilter sequence $\beta_0 = k$, $\beta_{n+1} = \rho_k(d(D_{\beta_n}))$, and uses a single proto-Berkeley embedding fixing $\vec{D}$ to force a least critical point $c$ to satisfy both $r(d(c)) = d(c)$ and $r(d(c)) = e(t(c)) > d(c)$. Companion `research-notes` explicitly leave rank-Berkeley and Reinhardt cardinals open (deriving a proper class of weakly Mahlo cardinals from rank-Berkeley).
- **How we use it:** Closes Probe B-2 cleanly and supplies our new Strategy Family 7 engine (including our pure-$\mathrm{ZF}$ sharpening refuting $\omega\text{-Ord-Berkeley}$ and our Option 2 / Probe B-3 analysis of bare rank-only $(\omega\text{-HB})$ and finite-test critical-point escalation).

### Viale (2007)
- **Citation:** M. Viale, *A family of covering properties for forcing axioms and strongly compact cardinals*, `arXiv:math/0703091` (2007).
- **Local archive:** `/hdd/prove2me/research_papers/Viale_2007_covering_properties_SCH.pdf`
- **What it offers:** Covering properties and Silver/Solovay/PFA results on the Singular Cardinals Hypothesis.
- **How we use it:** Background for our completed `SingularCardinals` / `JechSetTheory` Prove2Me proofs (`scott`, `solovay`, `cf_eq_aleph0_of_least_sch_counterexample`, `sch_of_sch_cof_aleph0_same_univ`).

---

## 5. Withdrawn / Cautionary Preprints

### McCallum (2026, Withdrawn)
- **Citation:** R. McCallum, *Inconsistency of Reinhardt cardinals with $\mathsf{ZF}$*, `arXiv:2601.10231v1` (posted Jan 2026, withdrawn Aug 2026).
- **Local archive:** `/hdd/prove2me/research_papers/McCallum_2026_withdrawn_v1_2601.10231v1.pdf`
- **What it offers:** Attempted to refute a $\Sigma_1$-elementary $j : V_{\lambda+3} \prec V_{\lambda+3}$ in pure $\mathrm{ZF}$ by forcing well-orderings of $V_{\kappa'_n}$ along the critical sequence via Woodin's $\mathbb{Q}_{\kappa'_n}$ and attempting to build a choice set on $[\lambda]^\omega$ / $\omega$-Jónsson function on $\lambda$ inside a direct-limit substructure via trees of finite-level embeddings. Withdrawn by the author after an error was identified in the claim (Section 4, pp. 15–16) that Skolem functions $(V_{\lambda+1})^k \to V_{\lambda+1}$ exist without well-ordering $V_{\lambda+1}$ and can be chosen continuous in the product topology $\prod_n V_{\kappa'_n}$.
- **How we use it:** Logged in `DEAD_ENDS.md` (`M6`) as a concrete warning against false product-topology continuity claims for $V_{\lambda+1}$ Skolem functions and non-ZF direct-limit substructures.

---

## 6. Prove2Me Platform Entries

- **Primary Mission:** *The Kunen inconsistency without Choice: does $\mathrm{ZF}$ refute Reinhardt cardinals?* (`055dd4d3-430c-4cb5-9f2b-d64b2fde04d2`).
- **Published Definitions (`KunenZF`):**
  - `KunenZF_language` (`b77522fa-6c73-4580-b96e-4ac158e9e19c`)
  - `KunenZF_theory` (`129130b5-f5fa-44b8-ac66-50836ece718f`)
  - `KunenZF_godel` (`81b88528-726c-56cf-bfc0-7edb85b5624e`, authored by us)
  - `KunenZF_stationary` (`af5aaad3-6ae2-4083-846e-719668343d0f`, authored by us)
  - `KunenZF_critical` (`b075f362-9098-4f9f-8a36-ebe58aeeaad8`, authored by us)
- **Audited External Entries (Flagged in `DEAD_ENDS.md`):**
  - `KunenZF.kunen_inconsistency_zf` (`1deb2a22-5489-4f56-ac2d-a981c1ae996f`, marked `Disproved` via `PEmpty` bug)
  - `Bagaria.kunen_no_segment_embedding` (`1e0fe656-d6c1-40bb-b8b8-ceb998307ce4`, unconstrained `rank` + missing AC)
  - `OmegaLogic.omega_conjecture` (`23858964-2d3d-43db-8525-f19ffbe7529d`), `OmegaLogic.omega_soundness` (`1c8e0aed-e608-4768-9b13-2b015f3e006f`), `OmegaLogic.soundness_iff_satisfiable_imp_consistent` (`735f1541-5a2e-4229-bd3c-3f70ac20ba62`), `OmegaLogic.completeness_iff_consistent_imp_satisfiable` (`e69fb4f4-d8cf-4fc0-afdb-71be759c96bd`)
