import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Counting permutations by their restriction to a subset

For an embedding `e : ι ↪ α`, the map `τ ↦ τ ∘ e` from permutations of `α` to embeddings `ι ↪ α`
has fibres of constant size.
-/

open Finset

namespace LatinAsymptotics

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem card_fiber_perm (e f : ι ↪ α) :
    (univ.filter fun τ : Equiv.Perm α ↦ e.trans τ.toEmbedding = f).card
      = (univ.filter fun τ : Equiv.Perm α ↦ e.trans τ.toEmbedding = e).card := by
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair e f e.injective f.injective
  refine card_bij' (fun τ _ ↦ ρ⁻¹ * τ) (fun τ _ ↦ ρ * τ) ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    ext a
    have := DFunLike.congr_fun hτ a
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at this
    simp [this, ← hρ a]
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    ext a
    have := DFunLike.congr_fun hτ a
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at this
    simp [this, hρ a]
  · intro τ _; simp
  · intro τ _; simp

omit [DecidableEq ι] in
/-- Counting permutations `τ` by a property of `τ ∘ e`. -/
theorem card_perm_comp (e : ι ↪ α) (P : (ι ↪ α) → Prop) [DecidablePred P] :
    (Fintype.card α).descFactorial (Fintype.card ι)
        * (univ.filter fun τ : Equiv.Perm α ↦ P (e.trans τ.toEmbedding)).card
      = (Fintype.card α).factorial * (univ.filter fun f : ι ↪ α ↦ P f).card := by
  set c := (univ.filter fun τ : Equiv.Perm α ↦ e.trans τ.toEmbedding = e).card
  have key : ∀ (Q : (ι ↪ α) → Prop) [DecidablePred Q],
      (univ.filter fun τ : Equiv.Perm α ↦ Q (e.trans τ.toEmbedding)).card
        = c * (univ.filter fun f : ι ↪ α ↦ Q f).card := by
    intro Q _
    rw [card_eq_sum_card_fiberwise (f := fun τ : Equiv.Perm α ↦ e.trans τ.toEmbedding)
      (t := univ.filter fun f : ι ↪ α ↦ Q f) (fun τ hτ ↦ by simpa using hτ)]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun f hf ↦ ?_
    show _ = (univ.filter fun τ : Equiv.Perm α ↦ e.trans τ.toEmbedding = e).card
    rw [← card_fiber_perm e f]
    congr 1
    ext τ
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    constructor
    · exact fun h ↦ h.2
    · exact fun h ↦ ⟨h ▸ hf, h⟩
  have h1 := key (fun _ ↦ True)
  simp only [filter_true, card_univ, Fintype.card_perm, Fintype.card_embedding_eq] at h1
  rw [key P, h1]
  ring

theorem descFactorial_mul_pow_le {d n : ℕ} (hdn : d ≤ n) :
    ∀ j, (d - 1).descFactorial j * n ^ j ≤ d ^ j * (n - 1).descFactorial j
  | 0 => by simp
  | j + 1 => by
    have ih := descFactorial_mul_pow_le hdn j
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h : (d - 1 - j) * n ≤ d * (n - 1 - j) := by
      rcases Nat.lt_or_ge j (d - 1) with hj | hj
      · obtain ⟨a, rfl⟩ : ∃ a, d = a + j + 2 := ⟨d - j - 2, by omega⟩
        obtain ⟨t, rfl⟩ : ∃ t, n = a + j + 2 + t := ⟨n - (a + j + 2), by omega⟩
        have h1 : a + j + 2 - 1 - j = a + 1 := by omega
        have h2 : a + j + 2 + t - 1 - j = a + 1 + t := by omega
        rw [h1, h2]
        nlinarith
      · rw [Nat.sub_eq_zero_of_le hj]; simp
    calc (d - 1 - j) * (d - 1).descFactorial j * (n ^ j * n)
        = ((d - 1).descFactorial j * n ^ j) * ((d - 1 - j) * n) := by ring
      _ ≤ (d ^ j * (n - 1).descFactorial j) * (d * (n - 1 - j)) := Nat.mul_le_mul ih h
      _ = d ^ j * d * ((n - 1 - j) * (n - 1).descFactorial j) := by ring

/-- Equation (prob) of the paper, in counting form: the number of orders of the `n` rows in which
the row `m` is in position `k` and the `j` rows of `J` are in positions after `k` is at most
`n! / n * (d / n) ^ j`, where `d = n - k`. -/
theorem card_perm_rows {n : ℕ} (k m : Fin n) (J : Finset (Fin n)) (hm : m ∉ J) :
    n ^ (J.card + 1) * (univ.filter fun π : Equiv.Perm (Fin n) ↦
        π k = m ∧ ∀ a ∈ J, k < π.symm a).card ≤ n.factorial * (n - k) ^ J.card := by
  set A := insert m J with hA
  let e : {x // x ∈ A} ↪ Fin n := Function.Embedding.subtype _
  let P : ({x // x ∈ A} ↪ Fin n) → Prop := fun f ↦
    f ⟨m, mem_insert_self m J⟩ = k ∧ ∀ a (h : a ∈ J), k < f ⟨a, mem_insert_of_mem h⟩
  have hcard : Fintype.card {x // x ∈ A} = J.card + 1 := by
    rw [Fintype.card_coe, hA, card_insert_of_notMem hm]
  have h1 : (univ.filter fun π : Equiv.Perm (Fin n) ↦ π k = m ∧ ∀ a ∈ J, k < π.symm a).card
      = (univ.filter fun τ : Equiv.Perm (Fin n) ↦ P (e.trans τ.toEmbedding)).card := by
    refine card_bij' (fun π _ ↦ π.symm) (fun τ _ ↦ τ.symm) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      exact ⟨by simp [e, ← hπ.1], fun a h ↦ hπ.2 a h⟩
    · intro τ hτ
      simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      refine ⟨?_, fun a h ↦ by simpa [e] using hτ.2 a h⟩
      have := hτ.1
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, e,
        Function.Embedding.subtype_apply] at this
      rw [← this]; simp
  have h2 := card_perm_comp e P
  rw [Fintype.card_fin, hcard] at h2
  have h3 : (univ.filter fun f : {x // x ∈ A} ↪ Fin n ↦ P f).card
      ≤ (n - k - 1).descFactorial J.card := by
    have : Fintype.card ({x // x ∈ J} ↪ {x : Fin n // k < x}) = (n - k - 1).descFactorial J.card := by
      rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_subtype]
      congr 1
      rw [show (univ.filter fun x : Fin n ↦ k < x) = Ioi k by ext; simp, Fin.card_Ioi]
      omega
    rw [← this, ← Fintype.card_subtype]
    refine Fintype.card_le_of_injective (fun f ↦ ⟨fun a ↦ ⟨f.1 ⟨a.1, mem_insert_of_mem a.2⟩,
      f.2.2 a.1 a.2⟩, fun a b hab ↦ ?_⟩) fun f g hfg ↦ ?_
    · have := f.1.injective (Subtype.ext_iff.1 hab)
      have h' : a.1 = b.1 := by simpa using this
      exact Subtype.ext h'
    · refine Subtype.ext (DFunLike.ext _ _ fun x ↦ ?_)
      rcases mem_insert.1 x.2 with hx | hx
      · have : x = ⟨m, mem_insert_self m J⟩ := Subtype.ext hx
        rw [this, f.2.1, g.2.1]
      · have := DFunLike.congr_fun hfg ⟨x.1, hx⟩
        exact Subtype.ext_iff.1 this
  have hpos : 0 < n.descFactorial (J.card + 1) := by
    refine Nat.descFactorial_pos.2 ?_ |>.trans_le le_rfl
    rw [← hcard]
    simpa using Fintype.card_le_of_embedding e
  have hn : 0 < n := Fin.pos k
  have h4 : n.descFactorial (J.card + 1) = n * (n - 1).descFactorial J.card := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact Nat.succ_descFactorial_succ _ _
  have h5 := descFactorial_mul_pow_le (d := n - k) (n := n) (Nat.sub_le _ _) J.card
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc n.descFactorial (J.card + 1) * (n ^ (J.card + 1) * _)
      = n ^ (J.card + 1) * (n.factorial * (univ.filter fun f : {x // x ∈ A} ↪ Fin n ↦ P f).card) := by
        rw [h1, ← h2]; ring
    _ ≤ n ^ (J.card + 1) * (n.factorial * (n - k - 1).descFactorial J.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = n.factorial * n * ((n - k - 1).descFactorial J.card * n ^ J.card) := by ring
    _ ≤ n.factorial * n * ((n - k) ^ J.card * (n - 1).descFactorial J.card) :=
        Nat.mul_le_mul_left _ h5
    _ = n.descFactorial (J.card + 1) * (n.factorial * (n - k) ^ J.card) := by rw [h4]; ring

end LatinAsymptotics
