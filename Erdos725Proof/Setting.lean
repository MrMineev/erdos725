import LatinAsymptotics.Switching.SymLevel2
import LatinAsymptotics.Switching.LinkSym2
import LatinAsymptotics.Switching.Rules
import LatinAsymptotics.Switching.LinkBound
import LatinAsymptotics.Switching.Compare
import LatinAsymptotics.Switching.Append
import Erdos725Proof.Identities

/-!
# Section 6 of the paper: the setting, the symmetries and the switches

This file and `Erdos725Proof/SettingIdentities.lean` formalise Section 6 of the paper
(`sec:setting`, "Rectangles far from squares: setting and exact identities"). Almost all of the
section is already proved in `LatinAsymptotics/Switching/`, for a general number `m` of rows and
a general level `J`; the table below gives, for each statement of the section, the Lean theorem
that proves it. What is new here is: the probabilities `prob`, `abar` and the bridges from count
identities to the paper's identities between probabilities; the general form of Lemma `lem:X`;
the missing parts of Lemma `lem:sw`; Lemmas `lem:O` and `lem:C` in the (undirected) form of the
paper, with `lem:C`(1) and `lem:C`(3) for an arbitrary event `Z`; Lemma `lem:1` as a product;
and, in `SettingIdentities.lean`, Lemma `lem:3`(i) for every `J` and the differences of Lemmas
`lem:79`(ii) and `lem:9` with the error events `B₈`, `B₉` of the paper.

## Dictionary

Names without a namespace are in `LatinAsymptotics.Switching`; names of the form `Setting.*` are
in `Erdos725Proof.Setting` (this file and `SettingIdentities.lean`).

* `Ω_J` is `Om m n J`, `N^(J)` is `(Om m n J).card`, `U_{cs}` is `Occ c s`, an index `i` is free
  for `J` if `J ≤ i.val`. Level `J` of the paper with last matched pair `x = y = J - 1` is level
  `J + 1` here, with `x : Fin n`, `x.val = J` (`⟨J, hJ⟩` in `LatinAsymptotics/Switching/`).
* All identities are stated for the counts `cnt J P = |{R ∈ Ω_J : P R}|`. With
  `prob J P = cnt J P / N^(J)` (the paper's `P_J`) and `abar m n J = N^(J+1) / N^(J)` (the
  paper's `ā_J`), a count identity `cnt (J+1) A + cnt J D = cnt (J+1) B + cnt J C` is the same as
  `P_{J+1}(A) - P_{J+1}(B) = [P_J(C) - P_J(D)] / ā_J` (`Setting.prob_succ_sub`), and
  `cnt (J+1) A ≤ cnt (J+1) B + cnt J C` gives `P_{J+1}(A) - P_{J+1}(B) ≤ P_J(C) / ā_J`
  (`Setting.prob_succ_sub_le`).
* The symmetry `(π, π')` is `act π π'`, and the condition on `(π, π')` is `Compat J π π'`
  (`act_mem_Om`, `cnt_act`); the exchange of columns and symbols is `inv` (`cnt_inv`).
* `swap_Q` is `swapOn T c c'`, where `T` is a set of rows which is `Closed R c c' T` (a union of
  components of `Γ_{c,c'}`). The components themselves are not defined: the path of a symbol is
  the set of rows `chainRows`, the switch of the path of `g` is `pathSwap c c' g`, and its symbol
  version is `symSwap h h' v` (the switch of the path of the column `v` in `Γˢʸᵐ_{h,h'}`).
* `Link R c c' s g` is the *directed* form of `s ∼ g in Γ_{c,c'}`: `s` is in the column `c` only,
  and its path ends at `g`, in the column `c'` only. The paper's `s ∼ g` is
  `Setting.Adj R c c' s g = Link R c c' s g ∨ Link R c' c s g`, and for free columns
  `P_J(s ∼ g) = 2 P_J(Link R c c' s g)` (`Setting.cnt_adj`). So `τ_J`, `τ^M_J`, `𝔮_J`, `𝔲_J`,
  `𝔳_J`, `σ_J`, `D_J` of the paper are twice the corresponding quantities with `Link`, and every
  identity below is the identity of the paper divided by `2`.
* `C(v)` is `TouchPair t t' c c' v R ∨ TouchPair t' t c c' v R` (`Touch R h h' v x`: the path of
  the column `v`, which contains `h` and not `h'`, in `Γˢʸᵐ_{h,h'}` contains the column `x`).
  `Z⁻(v)` of Lemma `lem:9` is `SwBad c c' s h t t' v`, and `Z⁺(v)` is replaced by its image
  `SwBad c c' s h t' t v` under the switch `ȷ_v`, which has the same count (`cnt_symSwap_bij`).

## The statements of Section 6 and their Lean proofs

| Paper | Lean theorem | Remarks |
|---|---|---|
| `B_R` is `d`-regular | `Erdos725Proof.isRegular_supp`, `Erdos725Proof.IsRegular.compl` | |
| `N^(0) = L(m,n)` | `card_Om_zero` | |
| `eq:ends`: `n! N^(n) = L(m+1,n)` | `factorial_mul_card_Om` | |
| symmetries of `Ω_J` | `act_mem_Om`, `cnt_act`, `cnt_inv`, `Setting.compat_swap_col`, `Setting.compat_swap_sym` | |
| `lem:X` | `Setting.exchangeable_col`, `Setting.exchangeable_sym` (new, from `sum_cnt_le`) | instances used before: `cnt_and_link_le`, `cnt_link_touch_le` |
| `lem:sw`, `swap_Q R ∈ Ω_J` | `isLatin_swapOn`, `swapOn_mem_Om` | |
| `lem:sw`, `Γ(swap_Q R) = Γ(R)` | `Setting.edge_swapOn` (new), `closed_swapOn` | row by row |
| `lem:sw`, involutions, commute | `swapOn_swapOn`, `Setting.swapOn_swapOn_comm` (new) | |
| `lem:sw`, ends in different columns | `Setting.link_ends` (from `Link.occ_left`, `Link.not_occ`, `Link.occ_right`, `Link.not_occ_right`) | built into `Link`, see the remark |
| orbits, free action | `pathSwap_spec`, `symSwap_spec`, `cnt_symSwap_bij` | only the involutions which are used |
| `lem:O` | `Setting.orbit` (from `cnt_orbit` / `card_orbit` and `Setting.cnt_link_swap`) | `cnt_orbit` is the directed form |
| `lem:C`(1), columns and symbols | `Setting.free_matched_col`, `Setting.free_matched_sym` (new, any `Z`) | |
| `lem:C`(2) | `Setting.free_matched_orbit`; `cnt_matched_eq_of_inv` is (1)+(2) | |
| `lem:C`(3), columns and symbols | `Setting.switch_error_col`, `Setting.switch_error_sym` (from `cnt_occ_switch_le`, `cnt_occ_symSwitch_le`; also `cnt_switch_le`) | one direction at a time; see the remark |
| `lem:1` | `card_Om_succ`, `cnt_succ`, `Setting.abar_eq`, `Setting.L_succ_eq_prod`, `Setting.L_succ_div` | |
| `lem:2` | `cnt_occ_recursion` (uses `cnt_occ_matched_eq`, `sum_cnt_occ`), `Setting.occ_recursion` | |
| `lem:2`, `a_J ≤ m/n`, `1/ā_J ≤ λ` | `mul_cnt_occ_le`, `card_Om_succ_ge`, `Setting.prob_occ_le`, `Setting.abar_ge` | |
| `lem:3`(i) | `Setting.sum_link_rule` (every `J`), `cnt_link_sum_eq` (`J ≥ 1`), `sum_cnt_link`, `cnt_link_matched`, `Setting.cnt_occ_only` | |
| `lem:3`(ii) | `sum_cnt_overlap` (every `J`), `cnt_overlap_sum_eq` (`J ≥ 1`), `cnt_overlap_matched` | |
| `lem:4` | `cnt_overlap_matched_eq`, `Setting.overlap_matched_sub` | |
| `lem:5`(i) | `cnt_link_matched_eq`, `Setting.link_matched_sub` | |
| `lem:5`(ii) | `cnt_link_occ_le` (each direction), also `cnt_link_occ_sub` with `cnt_swBad_le` | |
| `lem:79`(i), sum rule | `sum_cnt_link_occ` (with `cnt_link_occ_free`) | |
| `lem:79`(i), difference | `cnt_link_occ_level`, first part | its second part is a bound of the right side by `lem:X` |
| `lem:79`(ii), sum rule | `sum_cnt_link_sym`, `sum_cnt_link_sym'` (with `cnt_link_sym_free`, `cnt_link_sym_free'`) | for the column `c` and for the column `c'` |
| `lem:79`(ii), difference | `Setting.link_sym_matched` (new) | `cnt_link_sym_level` is a consequence with the error bounded by `lem:X` |
| `lem:79`(iii) | `sum_cnt_link_diff` (with `cnt_link_col_free`) | the terms for `c` and `c'` are not merged |
| `lem:9`, `D = P(Z⁺) - P(Z⁻)` | `cnt_link_occ_sub` | |
| `lem:9`, `P(Z^±) ≤ σ` | `cnt_swBad_le` | |
| `lem:9`, `D_K - D^M_K` | `Setting.swBad_matched`, `Setting.D_matched_free` (new) | `cnt_swBad_level` is a consequence with the error bounded by `lem:X` |

## Differences from the paper

* The components of `Γ_{c,c'}`, the orbits, and the free transitive action of `(ℤ/2)^#components`
  are not formalised as such. `Link` is defined by following the path from its start, so the
  statement "the two ends of a path lie in different columns" is part of the definition and
  `Setting.link_ends` only records it; that `Link R c c' s g` holds exactly when `s`, `g` are the
  ends of a path component in the graph-theoretic sense is not proved (nor needed).
* `lem:C`(2) is `lem:O` with `(c, c') = (x, c₀)` and with the roles of `g` and `y` exchanged.
* `lem:C`(3): each of the two one-sided bounds is proved with the hypothesis on one of the two
  switches only, and with the smaller error `P(Z ∩ B ∩ (U_{cg} ∖ U_{c'g}))`; the `ι`-invariance
  of `B` assumed in the paper is not needed.
* `Setting.occ_recursion`, `Setting.abar_eq`, `Setting.abar_ge` and `Setting.L_succ_div` need
  `Ω` to be nonempty (`prob` and `abar` are `0` on an empty `Ω`); the paper assumes this
  silently. The count forms need no such hypothesis.
* Theorems `thm:C` and `thm:Crow`, which are only stated in Section 6, are not proved here
  (they are the content of Sections 7–9); `thm:C` is `TheoremC` in
  `Erdos725Proof/AssemblyInputs.lean`. Nothing in this file discharges it by itself.
-/

open Finset LatinAsymptotics.Switching

namespace Erdos725Proof.Setting

variable {m n : ℕ}

/- ## The measures `P_J` -/

/-- The paper's `P_J(P)`: the fraction of the rectangles of `Ω_J = Om m n J` with the property
`P`. It is `0` if `Ω_J` is empty. -/
noncomputable def prob (J : ℕ) (P : PRect m n → Prop) : ℝ :=
  (cnt J P : ℝ) / (Om m n J).card

/-- The paper's `ā_J = N^(J+1) / N^(J)`. It is `0` if `Ω_J` is empty. -/
noncomputable def abar (m n J : ℕ) : ℝ :=
  ((Om m n (J + 1)).card : ℝ) / (Om m n J).card

theorem cnt_le_card (J : ℕ) (P : PRect m n → Prop) : cnt J P ≤ (Om m n J).card := by
  classical
  rw [cnt_eq]
  exact card_filter_le _ _

/-- The count of a disjoint union. -/
theorem cnt_or {J : ℕ} {P Q : PRect m n → Prop} (h : ∀ R ∈ Om m n J, P R → ¬ Q R) :
    cnt J (fun R ↦ P R ∨ Q R) = cnt J P + cnt J Q := by
  rw [cnt_split J (fun R ↦ P R ∨ Q R) P]
  congr 1
  · exact cnt_congr fun R _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl h, h⟩⟩
  · exact cnt_congr fun R hR ↦
      ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hq ↦ ⟨Or.inr hq, fun hp ↦ h R hR hp hq⟩⟩

theorem card_Om_succ_le (m n J : ℕ) : (Om m n (J + 1)).card ≤ (Om m n J).card :=
  card_le_card (Om_succ_subset J)

/-- `ā_J · N^(J) = N^(J+1)`, with no hypothesis. -/
theorem abar_mul (m n J : ℕ) :
    abar m n J * ((Om m n J).card : ℝ) = (Om m n (J + 1)).card := by
  unfold abar
  rcases Nat.eq_zero_or_pos (Om m n J).card with h | h
  · have h' : (Om m n (J + 1)).card = 0 :=
      Nat.eq_zero_of_le_zero (h ▸ card_Om_succ_le m n J)
    simp [h, h']
  · have : ((Om m n J).card : ℝ) ≠ 0 := by positivity
    field_simp

theorem prob_div_abar {J : ℕ} (h1 : 0 < (Om m n (J + 1)).card) (C : PRect m n → Prop) :
    prob J C / abar m n J = (cnt J C : ℝ) / (Om m n (J + 1)).card := by
  have h0 : 0 < (Om m n J).card := h1.trans_le (card_Om_succ_le m n J)
  have h0' : ((Om m n J).card : ℝ) ≠ 0 := by positivity
  have h1' : ((Om m n (J + 1)).card : ℝ) ≠ 0 := by positivity
  unfold prob abar
  field_simp

/-- **Bridge from counts to probabilities (identities).** A count identity
`|A ∩ Ω_{J+1}| + |D ∩ Ω_J| = |B ∩ Ω_{J+1}| + |C ∩ Ω_J|` is the identity
`P_{J+1}(A) - P_{J+1}(B) = [P_J(C) - P_J(D)] / ā_J` of the paper. No hypothesis on `Ω` is
needed (if `Ω_{J+1}` is empty both sides are `0`). -/
theorem prob_succ_sub {J : ℕ} {A B C D : PRect m n → Prop}
    (h : cnt (J + 1) A + cnt J D = cnt (J + 1) B + cnt J C) :
    prob (J + 1) A - prob (J + 1) B = (prob J C - prob J D) / abar m n J := by
  rcases Nat.eq_zero_or_pos (Om m n (J + 1)).card with h1 | h1
  · simp [prob, abar, h1]
  · rw [sub_div, prob_div_abar h1, prob_div_abar h1]
    have h1' : ((Om m n (J + 1)).card : ℝ) ≠ 0 := by positivity
    have hc : (cnt (J + 1) A : ℝ) + cnt J D = cnt (J + 1) B + cnt J C := by exact_mod_cast h
    unfold prob
    field_simp
    linarith

/-- **Bridge from counts to probabilities (inequalities).** A count inequality
`|A ∩ Ω_{J+1}| ≤ |B ∩ Ω_{J+1}| + |C ∩ Ω_J|` is the inequality
`P_{J+1}(A) - P_{J+1}(B) ≤ P_J(C) / ā_J` of the paper. -/
theorem prob_succ_sub_le {J : ℕ} {A B C : PRect m n → Prop}
    (h : cnt (J + 1) A ≤ cnt (J + 1) B + cnt J C) :
    prob (J + 1) A - prob (J + 1) B ≤ prob J C / abar m n J := by
  rcases Nat.eq_zero_or_pos (Om m n (J + 1)).card with h1 | h1
  · simp [prob, abar, h1]
  · rw [prob_div_abar h1]
    have hc : (cnt (J + 1) A : ℝ) ≤ cnt (J + 1) B + cnt J C := by exact_mod_cast h
    unfold prob
    rw [← sub_div]
    gcongr
    linarith

/- ## Symmetries -/

/-- A transposition of two free columns is a symmetry of `Ω_J`. -/
theorem compat_swap_col {J : ℕ} {a b : Fin n} (ha : J ≤ a.val) (hb : J ≤ b.val) :
    Compat J (Equiv.swap a b) 1 := by
  intro i hi
  have h : Equiv.swap a b i = i := swap_fix ha hb i hi
  rw [h]
  exact ⟨hi, rfl⟩

/-- A transposition of two free symbols is a symmetry of `Ω_J`. -/
theorem compat_swap_sym {J : ℕ} {a b : Fin n} (ha : J ≤ a.val) (hb : J ≤ b.val) :
    Compat J 1 (Equiv.swap a b) := by
  intro i hi
  exact ⟨hi, swap_fix ha hb i hi⟩

/- ## Lemma `lem:X`: exchangeability -/

open scoped Classical in
/-- Exchangeability from equal counts. -/
theorem exchangeable_of_eq {J : ℕ} (F : Finset (Fin n)) (Z : PRect m n → Prop)
    (B : Fin n → PRect m n → Prop) (k : ℕ)
    (hk : ∀ R ∈ Om m n J, (F.filter fun v ↦ B v R).card ≤ k)
    (heq : ∀ v ∈ F, ∀ w ∈ F, cnt J (fun R ↦ Z R ∧ B w R) = cnt J (fun R ↦ Z R ∧ B v R))
    {v : Fin n} (hv : v ∈ F) :
    F.card * cnt J (fun R ↦ Z R ∧ B v R) ≤ k * cnt J Z := by
  have h1 := sum_cnt_le (J := J) Z (fun v R ↦ v ∈ F ∧ B v R) k (fun R hR ↦ by
    refine le_trans (le_of_eq ?_) (hk R hR)
    congr 1
    ext v
    simp)
  calc F.card * cnt J (fun R ↦ Z R ∧ B v R)
      = ∑ w ∈ F, cnt J (fun R ↦ Z R ∧ B w R) := by
        rw [sum_congr rfl fun w hw ↦ heq v hv w hw, sum_const, smul_eq_mul]
    _ = ∑ w ∈ F, cnt J (fun R ↦ Z R ∧ w ∈ F ∧ B w R) :=
        sum_congr rfl fun w hw ↦ cnt_congr fun R _ ↦ by simp [hw]
    _ ≤ ∑ w, cnt J (fun R ↦ Z R ∧ w ∈ F ∧ B w R) := sum_le_sum_of_subset (subset_univ _)
    _ ≤ k * cnt J Z := h1

open scoped Classical in
/-- **Lemma `lem:X` (exchangeability over free columns).** Let `F` be a set of columns free
for `J`, `Z` an event invariant under the transpositions of `F`, and `B v` events permuted by
these transpositions, at most `k` of which hold at a time. Then
`|F| · P_J(Z ∩ B_v) ≤ k · P_J(Z)`. -/
theorem exchangeable_col {J : ℕ} (F : Finset (Fin n)) (hF : ∀ v ∈ F, J ≤ v.val)
    (Z : PRect m n → Prop) (B : Fin n → PRect m n → Prop) (k : ℕ)
    (hk : ∀ R ∈ Om m n J, (F.filter fun v ↦ B v R).card ≤ k)
    (hZ : ∀ v ∈ F, ∀ w ∈ F, ∀ R ∈ Om m n J, Z (act (Equiv.swap v w) 1 R) ↔ Z R)
    (hB : ∀ v ∈ F, ∀ w ∈ F, ∀ R ∈ Om m n J, B w (act (Equiv.swap v w) 1 R) ↔ B v R)
    {v : Fin n} (hv : v ∈ F) :
    F.card * cnt J (fun R ↦ Z R ∧ B v R) ≤ k * cnt J Z := by
  refine exchangeable_of_eq F Z B k hk (fun v hv w hw ↦ ?_) hv
  rw [← cnt_act (compat_swap_col (hF v hv) (hF w hw)) (fun R ↦ Z R ∧ B w R)]
  exact cnt_congr fun R hR ↦ and_congr (hZ v hv w hw R hR) (hB v hv w hw R hR)

open scoped Classical in
/-- **Lemma `lem:X` (exchangeability over free symbols).** The same for a set `F` of symbols
free for `J`. -/
theorem exchangeable_sym {J : ℕ} (F : Finset (Fin n)) (hF : ∀ v ∈ F, J ≤ v.val)
    (Z : PRect m n → Prop) (B : Fin n → PRect m n → Prop) (k : ℕ)
    (hk : ∀ R ∈ Om m n J, (F.filter fun v ↦ B v R).card ≤ k)
    (hZ : ∀ v ∈ F, ∀ w ∈ F, ∀ R ∈ Om m n J, Z (act 1 (Equiv.swap v w) R) ↔ Z R)
    (hB : ∀ v ∈ F, ∀ w ∈ F, ∀ R ∈ Om m n J, B w (act 1 (Equiv.swap v w) R) ↔ B v R)
    {v : Fin n} (hv : v ∈ F) :
    F.card * cnt J (fun R ↦ Z R ∧ B v R) ≤ k * cnt J Z := by
  refine exchangeable_of_eq F Z B k hk (fun v hv w hw ↦ ?_) hv
  rw [← cnt_act (compat_swap_sym (hF v hv) (hF w hw)) (fun R ↦ Z R ∧ B w R)]
  exact cnt_congr fun R hR ↦ and_congr (hZ v hv w hw R hR) (hB v hv w hw R hR)

/- ## Lemma `lem:sw`: switches -/

/-- **Lemma `lem:sw`, the multigraph.** A switch does not change the edge
`{R[r,c], R[r,c']}` of any row, so `Γ_{c,c'}(swap R) = Γ_{c,c'}(R)`. -/
theorem edge_swapOn (T : Finset (Fin m)) (c c' : Fin n) (R : PRect m n) (r : Fin m) :
    s(swapOn T c c' R r c, swapOn T c c' R r c') = s(R r c, R r c') := by
  by_cases h : r ∈ T
  · rw [swapOn_left h, swapOn_right h, Sym2.eq_swap]
  · rw [swapOn_of_not_mem h]

/-- **Lemma `lem:sw`, commutation.** Switches in the same two columns commute. -/
theorem swapOn_swapOn_comm (T T' : Finset (Fin m)) (c c' : Fin n) (R : PRect m n) :
    swapOn T c c' (swapOn T' c c' R) = swapOn T' c c' (swapOn T c c' R) := by
  funext r
  by_cases h : r ∈ T <;> by_cases h' : r ∈ T' <;> simp [swapOn, h, h']

/-- **Lemma `lem:sw`, the ends of a path.** If `s` and `g` are the two ends of a path of
`Γ_{c,c'}`, with `s` in the column `c`, then `g` is in the column `c'`: each end is in exactly
one of the two columns and the two ends are in different columns. -/
theorem link_ends {R : PRect m n} (hR : IsLatin R) {c c' s g : Fin n} (h : Link R c c' s g) :
    Occ c s R ∧ ¬ Occ c' s R ∧ Occ c' g R ∧ ¬ Occ c g R :=
  ⟨h.occ_left, h.not_occ, h.occ_right, h.not_occ_right hR⟩

/-- The paper's `s ∼ g` in `Γ_{c,c'}`: the symbols `s` and `g` are the two ends of one path.
`Link R c c' s g` is the case in which `s` is in the column `c` (and `g` in `c'`). -/
def Adj (R : PRect m n) (c c' s g : Fin n) : Prop :=
  Link R c c' s g ∨ Link R c' c s g

/-- The switch of all components exchanges the two orientations of a path. -/
theorem cnt_link_swap {J : ℕ} {c c' : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val) (s g : Fin n)
    (Z : PRect m n → Prop) (hZ : ∀ T R, Z (swapOn T c c' R) ↔ Z R) :
    cnt J (fun R ↦ Z R ∧ Link R c' c s g) = cnt J (fun R ↦ Z R ∧ Link R c c' s g) := by
  rw [← cnt_act (compat_swap_col hc hc') (fun R ↦ Z R ∧ Link R c' c s g)]
  refine cnt_congr fun R hR ↦ and_congr ?_ ?_
  · have h : act (Equiv.swap c c') 1 R = swapOn univ c c' R := by
      funext r
      simp [act, swapOn]
    rw [h]
    exact hZ _ _
  · have h := link_act (π := Equiv.swap c c') (π' := 1) (c := c) (c' := c')
      (mem_Om.mp hR).1 (s := s) (g := g)
    simpa using h

/-- `P_J(Z₀ ∩ {s ∼ g}) = 2 P_J(Z₀ ∩ Link)` for a switch-invariant event `Z₀`. -/
theorem cnt_and_adj {J : ℕ} {c c' : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val) (s g : Fin n)
    (Z : PRect m n → Prop) (hZ : ∀ T R, Z (swapOn T c c' R) ↔ Z R) :
    cnt J (fun R ↦ Z R ∧ Adj R c c' s g) = 2 * cnt J (fun R ↦ Z R ∧ Link R c c' s g) := by
  have h2 := cnt_link_swap hc hc' s g Z hZ
  have h3 : cnt J (fun R ↦ Z R ∧ Adj R c c' s g)
      = cnt J (fun R ↦ Z R ∧ Link R c c' s g) + cnt J (fun R ↦ Z R ∧ Link R c' c s g) := by
    rw [← cnt_or (fun R _ h h' ↦ h'.2.not_occ h.2.occ_left)]
    exact cnt_congr fun R _ ↦ by unfold Adj; tauto
  omega

/-- `P_J(s ∼ g) = 2 P_J(Link)`: the paper's `τ_J` is twice the probability of a link. -/
theorem cnt_adj {J : ℕ} {c c' : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val) (s g : Fin n) :
    cnt (m := m) J (fun R ↦ Adj R c c' s g) = 2 * cnt (m := m) J (fun R ↦ Link R c c' s g) := by
  have h := cnt_and_adj (m := m) hc hc' s g (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
  simpa using h

/- ## Lemma `lem:O`: the orbit computation -/

/-- **Lemma `lem:O` (orbit computation).** Let `c`, `c'` be free columns, `g ≠ y` symbols and
`Z₀` an event invariant under all switches in the columns `c`, `c'`. Then
`P_J(Z₀ ∩ U_{c'g} ∩ U_{cy}) - P_J(Z₀ ∩ U_{cg} ∩ U_{cy}) = ½ P_J(Z₀ ∩ {g ∼ y in Γ_{c,c'}})`,
stated for the counts and multiplied by `2`. -/
theorem orbit {J : ℕ} {c c' : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val) {g y : Fin n}
    (hgy : g ≠ y) (Z : PRect m n → Prop) (hZ : ∀ T R, Z (swapOn T c c' R) ↔ Z R) :
    2 * cnt J (fun R ↦ Z R ∧ Occ c' g R ∧ Occ c y R)
      = 2 * cnt J (fun R ↦ Z R ∧ Occ c g R ∧ Occ c y R)
        + cnt J (fun R ↦ Z R ∧ Adj R c c' g y) := by
  have h1 := cnt_orbit hc hc' hgy Z hZ
  have h2 := cnt_link_swap hc hc' g y Z hZ
  have h3 := cnt_and_adj hc hc' g y Z hZ
  omega

/- ## Lemma `lem:C`: a free against a matched vertex -/

/-- The common part of the column and the symbol version of Lemma `lem:C`(1). -/
theorem free_matched_aux {J : ℕ} {x : Fin n} (hx : x.val = J) {π π' : Equiv.Perm (Fin n)}
    (hc : Compat J π π') (Z : PRect m n → Prop) (c g : Fin n)
    (h : ∀ R : PRect m n, Occ c g (act π π' R) ↔ Occ x x R) :
    cnt (J + 1) (fun R ↦ Z (act π π' R)) + cnt J (fun R ↦ Z R ∧ Occ c g R)
      = cnt (J + 1) Z + cnt J (fun R ↦ Z R ∧ Occ x x R) := by
  subst hx
  have h1 : cnt (x.val + 1) Z + cnt x.val (fun R ↦ Z R ∧ Occ x x R) = cnt x.val Z :=
    cnt_succ x.val x.isLt Z
  have h2 : cnt (x.val + 1) (fun R ↦ Z (act π π' R))
      + cnt x.val (fun R ↦ Z (act π π' R) ∧ Occ x x R)
      = cnt x.val (fun R ↦ Z (act π π' R)) := cnt_succ x.val x.isLt _
  have h3 : cnt x.val (fun R ↦ Z (act π π' R)) = cnt x.val Z := cnt_act hc Z
  have h4 : cnt x.val (fun R ↦ Z (act π π' R) ∧ Occ c g (act π π' R))
      = cnt x.val (fun R ↦ Z R ∧ Occ c g R) := cnt_act hc (fun R ↦ Z R ∧ Occ c g R)
  have h5 : cnt x.val (fun R ↦ Z (act π π' R) ∧ Occ c g (act π π' R))
      = cnt x.val (fun R ↦ Z (act π π' R) ∧ Occ x x R) :=
    cnt_congr fun R _ ↦ and_congr Iff.rfl (h R)
  omega

/-- **Lemma `lem:C`(1), columns.** Let `x = y = J` be the last matched pair for `J + 1`, `f` a
column free for `J + 1`, `π = (x f)` and `Z` any event. Then
`P_{J+1}(πZ) - P_{J+1}(Z) = [P_J(Z ∩ U_{xy}) - P_J(Z ∩ U_{fy})] / ā_J`, stated for the counts:
`|πZ ∩ Ω_{J+1}| + |Z ∩ U_{fy} ∩ Ω_J| = |Z ∩ Ω_{J+1}| + |Z ∩ U_{xy} ∩ Ω_J|`. -/
theorem free_matched_col {J : ℕ} {x f : Fin n} (hx : x.val = J) (hf : J + 1 ≤ f.val)
    (Z : PRect m n → Prop) :
    cnt (J + 1) (fun R ↦ Z (act (Equiv.swap x f) 1 R)) + cnt J (fun R ↦ Z R ∧ Occ f x R)
      = cnt (J + 1) Z + cnt J (fun R ↦ Z R ∧ Occ x x R) :=
  free_matched_aux hx (compat_swap_col hx.ge (by omega)) Z f x fun R ↦ by
    simpa using occ_act' (Equiv.swap x f) 1 R x x

/-- **Lemma `lem:C`(1), symbols.** For a symbol `g` free for `J + 1` and `π' = (y g)`,
`P_{J+1}(π'Z) - P_{J+1}(Z) = [P_J(Z ∩ U_{xy}) - P_J(Z ∩ U_{xg})] / ā_J`, stated for the
counts. -/
theorem free_matched_sym {J : ℕ} {x g : Fin n} (hx : x.val = J) (hg : J + 1 ≤ g.val)
    (Z : PRect m n → Prop) :
    cnt (J + 1) (fun R ↦ Z (act 1 (Equiv.swap x g) R)) + cnt J (fun R ↦ Z R ∧ Occ x g R)
      = cnt (J + 1) Z + cnt J (fun R ↦ Z R ∧ Occ x x R) :=
  free_matched_aux hx (compat_swap_sym hx.ge (by omega)) Z x g fun R ↦ by
    simpa using occ_act' 1 (Equiv.swap x g) R x x

/-- **Lemma `lem:C`(2).** If `Z = Z₀ ∩ U_{xg}` with `g ≠ y` and `Z₀` invariant under the
switches of `Γ_{x,f}`, the bracket of `lem:C`(1) is `-½ P_J(Z₀ ∩ {y ∼ g in Γ_{x,f}})`; stated
for the counts and multiplied by `2`. -/
theorem free_matched_orbit {J : ℕ} {x f : Fin n} (hx : x.val = J) (hf : J + 1 ≤ f.val)
    {g : Fin n} (hg : g ≠ x) (Z₀ : PRect m n → Prop)
    (hZ : ∀ T R, Z₀ (swapOn T x f R) ↔ Z₀ R) :
    2 * cnt J (fun R ↦ (Z₀ R ∧ Occ x g R) ∧ Occ f x R)
      = 2 * cnt J (fun R ↦ (Z₀ R ∧ Occ x g R) ∧ Occ x x R)
        + cnt J (fun R ↦ Z₀ R ∧ Adj R x f x g) := by
  have h := orbit (m := m) hx.ge (by omega : J ≤ f.val) (Ne.symm hg) Z₀ hZ
  have h1 : cnt J (fun R ↦ (Z₀ R ∧ Occ x g R) ∧ Occ f x R)
      = cnt J (fun R ↦ Z₀ R ∧ Occ f x R ∧ Occ x g R) := cnt_congr fun R _ ↦ by tauto
  have h2 : cnt J (fun R ↦ (Z₀ R ∧ Occ x g R) ∧ Occ x x R)
      = cnt J (fun R ↦ Z₀ R ∧ Occ x x R ∧ Occ x g R) := cnt_congr fun R _ ↦ by tauto
  omega

/-- **Lemma `lem:C`(3), columns, one direction.** Let `c`, `c'` be free columns and `ι` the
switch of the path of `g` in `Γ_{c,c'}`. If `Z` is preserved by `ι` on
`(U_{cg} ∖ U_{c'g}) ∖ B`, then `P_J(Z ∩ U_{cg}) - P_J(Z ∩ U_{c'g}) ≤ P_J(Z ∩ B)`. -/
theorem switch_error_col {J : ℕ} {c c' : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val)
    (g : Fin n) (Z B : PRect m n → Prop)
    (hZ : ∀ R ∈ Om m n J, Occ c g R → ¬ Occ c' g R → ¬ B R → Z R → Z (pathSwap c c' g R)) :
    cnt J (fun R ↦ Z R ∧ Occ c g R)
      ≤ cnt J (fun R ↦ Z R ∧ Occ c' g R)
        + cnt J (fun R ↦ Z R ∧ B R ∧ Occ c g R ∧ ¬ Occ c' g R) :=
  (cnt_occ_switch_le hc hc' g Z).trans (Nat.add_le_add_left
    (cnt_le fun R hR ⟨⟨h1, h2, h3⟩, h4⟩ ↦
      ⟨h1, by_contra fun hB ↦ h4 (hZ R hR h2 h3 hB h1), h2, h3⟩) _)

/-- **Lemma `lem:C`(3), symbols, one direction.** Let `h`, `h'` be free symbols and `ȷ` the
switch of the path of the column `v` in `Γˢʸᵐ_{h,h'}`. If `Z` is preserved by `ȷ` on
`(U_{vh} ∖ U_{vh'}) ∖ B`, then `P_J(Z ∩ U_{vh}) - P_J(Z ∩ U_{vh'}) ≤ P_J(Z ∩ B)`. -/
theorem switch_error_sym {J : ℕ} {h h' : Fin n} (hh : J ≤ h.val) (hh' : J ≤ h'.val)
    (v : Fin n) (Z B : PRect m n → Prop)
    (hZ : ∀ R ∈ Om m n J, Occ v h R → ¬ Occ v h' R → ¬ B R → Z R → Z (symSwap h h' v R)) :
    cnt J (fun R ↦ Z R ∧ Occ v h R)
      ≤ cnt J (fun R ↦ Z R ∧ Occ v h' R)
        + cnt J (fun R ↦ Z R ∧ B R ∧ Occ v h R ∧ ¬ Occ v h' R) :=
  (cnt_occ_symSwitch_le hh hh' v Z).trans (Nat.add_le_add_left
    (cnt_le fun R hR ⟨⟨h1, h2, h3⟩, h4⟩ ↦
      ⟨h1, by_contra fun hB ↦ h4 (hZ R hR h2 h3 hB h1), h2, h3⟩) _)

/- ## Lemma `lem:1` -/

/-- **Lemma `lem:1`, first part.** `ā_J = P_J(¬ U_{JJ}) = 1 - a_J`. -/
theorem abar_eq {J : ℕ} {x : Fin n} (hx : x.val = J) (h0 : 0 < (Om m n J).card) :
    abar m n J = 1 - prob J (Occ (m := m) x x) := by
  classical
  subst hx
  have h : (Om m n (x.val + 1)).card + cnt x.val (Occ (m := m) x x) = (Om m n x.val).card := by
    rw [cnt_eq]
    exact card_Om_succ x.val x.isLt
  have h' : ((Om m n (x.val + 1)).card : ℝ) + cnt x.val (Occ (m := m) x x)
      = (Om m n x.val).card := by exact_mod_cast h
  have h0' : ((Om m n x.val).card : ℝ) ≠ 0 := by positivity
  unfold abar prob
  field_simp
  linarith

theorem prod_abar (m n k : ℕ) :
    (∏ J ∈ range k, abar m n J) * ((Om m n 0).card : ℝ) = (Om m n k).card := by
  induction k with
  | zero => simp
  | succ k ih => rw [prod_range_succ, mul_right_comm, ih, mul_comm, abar_mul]

/-- **Lemma `lem:1`.** `L(m+1,n) = n! · ∏_{J<n} ā_J · L(m,n)`, with no hypothesis. -/
theorem L_succ_eq_prod (m n : ℕ) :
    (Erdos725.L (m + 1) n : ℝ)
      = n.factorial * (∏ J ∈ range n, abar m n J) * Erdos725.L m n := by
  have h1 : (Erdos725.L (m + 1) n : ℝ) = n.factorial * (Om m n n).card := by
    exact_mod_cast (factorial_mul_card_Om (m := m) (n := n)).symm
  have h2 : (Erdos725.L m n : ℝ) = (Om m n 0).card := by
    exact_mod_cast (card_Om_zero (m := m) (n := n)).symm
  rw [h1, h2, mul_assoc, prod_abar]

/-- **Lemma `lem:1`, the form of the paper.** `L(m+1,n)/L(m,n) = n! ∏_{J<n} ā_J`. -/
theorem L_succ_div (m n : ℕ) (h : Erdos725.L m n ≠ 0) :
    (Erdos725.L (m + 1) n : ℝ) / Erdos725.L m n
      = n.factorial * ∏ J ∈ range n, abar m n J := by
  have h' : (Erdos725.L m n : ℝ) ≠ 0 := by exact_mod_cast h
  rw [L_succ_eq_prod, mul_div_assoc, div_self h', mul_one]

end Erdos725Proof.Setting
