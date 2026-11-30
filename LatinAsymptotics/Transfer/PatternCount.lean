import LatinAsymptotics.Transfer.Pattern

/-!
# Counting copies of a pattern in a random Latin square (Lemma "patcount" of the paper)
-/

open Finset

namespace LatinAsymptotics

variable {n K : ℕ}

/-- Counting by determination: if the elements `(m, c)` of `D` are determined by `φ (m, c) ∈ B`
and the rows of the edges of `S`, then `|D| ≤ |B| n^|S|`. -/
theorem card_le_of_det {β : Type*} [DecidableEq β] (X : Rect n n)
    (D : Finset (Fin n × (Fin K → Fin n))) (B : Finset β) (φ : Fin n × (Fin K → Fin n) → β)
    (hφ : ∀ p ∈ D, φ p ∈ B) (v : Fin K) (S W : Finset (Fin K × Fin K))
    (hW : (pairGraph W).Connected)
    (hdet : ∀ p ∈ D, ∀ q ∈ D, φ p = φ q → (∀ e ∈ S, erow X p.1 p.2 e = erow X q.1 q.2 e) →
      p.1 = q.1 ∧ p.2 v = q.2 v ∧ ∀ e ∈ W, erow X p.1 p.2 e = erow X q.1 q.2 e) :
    D.card ≤ B.card * n ^ S.card := by
  classical
  have hc : (B ×ˢ (univ : Finset (↥S → Fin n))).card = B.card * n ^ S.card := by
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [← hc]
  refine card_le_card_of_injOn (fun p ↦ (φ p, fun g : ↥S ↦ erow X p.1 p.2 g.1)) ?_ ?_
  · intro p hp
    exact mem_coe.2 (mem_product.2 ⟨hφ p (mem_coe.1 hp), mem_univ _⟩)
  · intro p hp q hq h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := hdet p (mem_coe.1 hp) q (mem_coe.1 hq) h.1
      fun e he ↦ congrFun h.2 ⟨e, he⟩
    refine Prod.ext h1 (eq_of_erow_eq X p.1 hW h2 fun e he ↦ ?_)
    rw [h3 e he, h1]

/-- Averaging over the orders of the rows: pairs `(m, c)` whose edges lie in exactly `j` rows. -/
theorem perm_count (X : Rect n n) (k : Fin n) (E : Finset (Fin K × Fin K))
    (D : Finset (Fin n × (Fin K → Fin n))) (j : ℕ)
    (hD : ∀ p ∈ D, (E.image (erow X p.1 p.2)).card = j ∧ p.1 ∉ E.image (erow X p.1 p.2)) :
    n ^ (j + 1) * ∑ π : Equiv.Perm (Fin n),
        (univ.filter fun c : Fin K → Fin n ↦
          (π k, c) ∈ D ∧ ∀ e ∈ E, k < π.symm (erow X (π k) c e)).card
      ≤ n.factorial * (n - k) ^ j * D.card := by
  classical
  let r : Equiv.Perm (Fin n) → Fin n × (Fin K → Fin n) → Prop := fun π p ↦
    π k = p.1 ∧ p ∈ D ∧ ∀ e ∈ E, k < π.symm (erow X p.1 p.2 e)
  have h1 : ∑ π : Equiv.Perm (Fin n), (univ.filter fun c : Fin K → Fin n ↦
          (π k, c) ∈ D ∧ ∀ e ∈ E, k < π.symm (erow X (π k) c e)).card
      ≤ ∑ π : Equiv.Perm (Fin n), (univ.filter fun p ↦ r π p).card := by
    refine sum_le_sum fun π _ ↦ card_le_card_of_injOn (fun c ↦ (π k, c)) ?_ ?_
    · intro c hc
      have hc := (mem_filter.1 (mem_coe.1 hc)).2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, rfl, hc.1, hc.2⟩)
    · intro c _ c' _ h
      exact (Prod.mk.inj h).2
  have h2 : ∑ π : Equiv.Perm (Fin n), (univ.filter fun p ↦ r π p).card
      = ∑ p : Fin n × (Fin K → Fin n), (univ.filter fun π ↦ r π p).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
  have h3 : ∀ p : Fin n × (Fin K → Fin n), n ^ (j + 1) * (univ.filter fun π ↦ r π p).card
      ≤ if p ∈ D then n.factorial * (n - k) ^ j else 0 := by
    intro p
    by_cases hp : p ∈ D
    · rw [if_pos hp]
      obtain ⟨hj, hm⟩ := hD p hp
      have := card_perm_rows k p.1 (E.image (erow X p.1 p.2)) hm
      rw [hj] at this
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) this
      intro π hπ
      obtain ⟨-, h, -, h'⟩ := mem_filter.1 hπ
      refine mem_filter.2 ⟨mem_univ _, h, fun a ha ↦ ?_⟩
      obtain ⟨e, he, rfl⟩ := mem_image.1 ha
      exact h' e he
    · rw [if_neg hp]
      have : (univ.filter fun π ↦ r π p) = ∅ := filter_eq_empty_iff.2 fun π _ h ↦ hp h.2.1
      rw [this]; simp
  calc n ^ (j + 1) * _ ≤ n ^ (j + 1) * ∑ π : Equiv.Perm (Fin n), (univ.filter fun p ↦ r π p).card :=
        Nat.mul_le_mul_left _ h1
    _ = ∑ p : Fin n × (Fin K → Fin n), n ^ (j + 1) * (univ.filter fun π ↦ r π p).card := by
        rw [h2, mul_sum]
    _ ≤ ∑ p : Fin n × (Fin K → Fin n), if p ∈ D then n.factorial * (n - k) ^ j else 0 :=
        sum_le_sum fun p _ ↦ h3 p
    _ = n.factorial * (n - k) ^ j * D.card := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_comm]

/-- Copies in which two pairs of `T` lie in the same row: at most `|T|^2 n d^(|T|-1)`. -/
theorem card_copies_not_injOn (P : Pattern K) (X : Rect n n) (k : Fin n) :
    ((copies P X k).filter fun c ↦ ¬ Set.InjOn (erow X k c) (P.T : Set (Fin K × Fin K))).card
      ≤ P.T.card ^ 2 * (n * (n - k) ^ (P.T.card - 1)) := by
  classical
  set I := (P.T ×ˢ P.T).filter fun q ↦ q.1 ≠ q.2 with hI
  have hsub : ((copies P X k).filter fun c ↦
      ¬ Set.InjOn (erow X k c) (P.T : Set (Fin K × Fin K)))
      ⊆ I.biUnion fun q ↦ (copies P X k).filter fun c ↦ erow X k c q.1 = erow X k c q.2 := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
    simp only [Set.InjOn, not_forall] at hc2
    obtain ⟨g1, hg1, g2, hg2, he, hne⟩ := hc2
    exact mem_biUnion.2 ⟨(g1, g2), mem_filter.2 ⟨mem_product.2 ⟨hg1, hg2⟩, hne⟩,
      mem_filter.2 ⟨hc1, he⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hIc : I.card ≤ P.T.card ^ 2 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product, sq]
  refine le_trans (sum_le_sum fun q hq ↦ ?_) (by
    rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hIc)
  obtain ⟨hq1, hne⟩ := mem_filter.1 hq
  obtain ⟨hg1, hg2⟩ := mem_product.1 hq1
  have hc : ((univ : Finset (Fin n)) ×ˢ
      Fintype.piFinset fun _ : ↥(P.T.erase q.2) ↦ Ioi k).card ≤ n * (n - k) ^ (P.T.card - 1) := by
    rw [card_product, card_univ, Fintype.card_fin, Fintype.card_piFinset, prod_const, card_univ,
      Fintype.card_coe, card_erase_of_mem hg2, Fin.card_Ioi]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine le_trans (card_le_card_of_injOn
    (fun c ↦ (c P.f.1, fun g : ↥(P.T.erase q.2) ↦ erow X k c g.1)) ?_ ?_) hc
  · intro c hc
    have hc := (mem_filter.1 (mem_filter.1 (mem_coe.1 hc)).1).2
    refine mem_coe.2 (mem_product.2 ⟨mem_univ _, Fintype.mem_piFinset.2 fun g ↦ mem_Ioi.2 ?_⟩)
    exact hc.2 g.1 (mem_insert_of_mem (mem_of_mem_erase g.2))
  · intro c hc c' hc' h
    have e := (mem_filter.1 (mem_coe.1 hc)).2
    have e' := (mem_filter.1 (mem_coe.1 hc')).2
    simp only [Prod.mk.injEq] at h
    refine eq_of_erow_eq X k P.conn h.1 fun g hg ↦ ?_
    by_cases hgq : g = q.2
    · have := congrFun h.2 ⟨q.1, mem_erase.2 ⟨hne, hg1⟩⟩
      simp only at this
      rw [hgq, ← e, ← e', this]
    · exact congrFun h.2 ⟨g, mem_erase.2 ⟨hgq, hg⟩⟩

/-- Pairs `(m, c)` whose edges lie in pairwise distinct rows. -/
noncomputable def Pattern.DA (P : Pattern K) (X : Rect n n) : Finset (Fin n × (Fin K → Fin n)) :=
  univ.filter fun p ↦ Function.Injective p.2 ∧
    Set.InjOn (erow X p.1 p.2) (P.E : Set (Fin K × Fin K))

/-- Pairs `(m, c)` for which the edges of `T` lie in distinct rows and the edge of `f` lies in
the row of the edge of `g`. -/
noncomputable def Pattern.DG (P : Pattern K) (X : Rect n n) (g : Fin K × Fin K) :
    Finset (Fin n × (Fin K → Fin n)) :=
  univ.filter fun p ↦ Function.Injective p.2 ∧
    Set.InjOn (erow X p.1 p.2) (P.T : Set (Fin K × Fin K)) ∧
    erow X p.1 p.2 P.f = erow X p.1 p.2 g

theorem Pattern.card_DA_le (P : Pattern K) (X : Rect n n) :
    (P.DA X).card ≤ n ^ (P.T.card + 2) := by
  classical
  have := card_le_of_det X (P.DA X) (univ : Finset (Fin n × Fin n))
    (fun p ↦ (p.1, p.2 P.f.1)) (fun _ _ ↦ mem_univ _) P.f.1 P.T P.T P.conn
    (fun p _ q _ h hS ↦ ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2, hS⟩)
  refine this.trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

theorem Pattern.card_DG_le (P : Pattern K) (X : Rect n n) {g : Fin K × Fin K} (hg : g ∈ P.T) :
    (P.DG X g).card ≤ n ^ (P.T.card + 1) + 4 * intercalates X.1 * n ^ (P.T.card - 1) := by
  classical
  by_cases hgf : g = (P.f.2, P.f.1)
  · have := card_le_of_det X (P.DG X g) (icTriples X)
      (fun p ↦ (p.1, p.2 P.f.1, p.2 P.f.2)) ?_ P.f.1 (P.T.erase g) P.T P.conn ?_
    · rw [card_erase_of_mem hg] at this
      exact this.trans (le_trans (Nat.mul_le_mul_right _ (card_icTriples_le X))
        (Nat.le_add_left _ _))
    · intro p hp
      obtain ⟨-, hinj, -, hfg⟩ := mem_filter.1 hp
      refine mem_filter.2 ⟨mem_univ _, fun h ↦ P.hf (hinj h).symm, ?_⟩
      rw [hgf] at hfg
      exact hfg
    · intro p _ q _ h hS
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨h1, h2, fun e he ↦ ?_⟩
      by_cases heg : e = g
      · rw [heg, hgf]
        simp only [erow]
        rw [h1, h2, h3]
      · exact hS e (mem_erase.2 ⟨heg, he⟩)
  · obtain ⟨g', hg', hne, hconn⟩ := exists_exchange P hgf
    have := card_le_of_det X (P.DG X g) (univ : Finset (Fin n × Fin n))
      (fun p ↦ (p.1, p.2 P.f.1)) (fun _ _ ↦ mem_univ _) P.f.1 (P.T.erase g')
      (insert P.f (P.T.erase g')) hconn ?_
    · rw [card_erase_of_mem hg', card_univ, Fintype.card_prod, Fintype.card_fin] at this
      refine this.trans (le_trans (le_of_eq ?_) (Nat.le_add_right _ _))
      have ht : P.T.card = P.T.card - 1 + 1 := by
        have := card_pos.2 ⟨g, hg⟩
        omega
      rw [ht]
      simp only [Nat.add_sub_cancel]
      ring
    · intro p hp q hq h hS
      simp only [Prod.mk.injEq] at h
      refine ⟨h.1, h.2, fun e he ↦ ?_⟩
      rcases mem_insert.1 he with rfl | he
      · rw [(mem_filter.1 hp).2.2.2, (mem_filter.1 hq).2.2.2]
        exact hS g (mem_erase.2 ⟨fun e ↦ hne e.symm, hg⟩)
      · exact hS e he

theorem sum_perm_copies_le (P : Pattern K) (X : Rect n n) (k : Fin n) :
    n ^ 2 * ∑ π : Equiv.Perm (Fin n), (copies P (permRows π X) k).card
      ≤ n.factorial * (n ^ 2 * ((n - k) ^ (P.T.card + 1) + P.T.card * (n - k) ^ P.T.card
          + P.T.card ^ 2 * (n * (n - k) ^ (P.T.card - 1)))
        + 4 * P.T.card * (n - k) ^ P.T.card * intercalates X.1) := by
  classical
  have hn : 0 < n := Fin.pos k
  set t := P.T.card with ht
  set d := n - (k : ℕ) with hd
  let a : Equiv.Perm (Fin n) → ℕ := fun π ↦ (univ.filter fun c : Fin K → Fin n ↦
    (π k, c) ∈ P.DA X ∧ ∀ e ∈ P.E, k < π.symm (erow X (π k) c e)).card
  let γ : Fin K × Fin K → Equiv.Perm (Fin n) → ℕ := fun g π ↦
    (univ.filter fun c : Fin K → Fin n ↦
      (π k, c) ∈ P.DG X g ∧ ∀ e ∈ P.E, k < π.symm (erow X (π k) c e)).card
  let b : Equiv.Perm (Fin n) → ℕ := fun π ↦ ((copies P (permRows π X) k).filter fun c ↦
    ¬ Set.InjOn (erow (permRows π X) k c) (P.T : Set (Fin K × Fin K))).card
  have hsplit : ∀ π, (copies P (permRows π X) k).card ≤ a π + ∑ g ∈ P.T, γ g π + b π := by
    intro π
    have hsub : copies P (permRows π X) k ⊆
        ((univ.filter fun c : Fin K → Fin n ↦
            (π k, c) ∈ P.DA X ∧ ∀ e ∈ P.E, k < π.symm (erow X (π k) c e))
          ∪ P.T.biUnion fun g ↦ univ.filter fun c : Fin K → Fin n ↦
            (π k, c) ∈ P.DG X g ∧ ∀ e ∈ P.E, k < π.symm (erow X (π k) c e))
          ∪ (copies P (permRows π X) k).filter fun c ↦
            ¬ Set.InjOn (erow (permRows π X) k c) (P.T : Set (Fin K × Fin K)) := by
      intro c hc
      obtain ⟨-, hinj, hlate⟩ := mem_filter.1 hc
      have hlate' : ∀ e ∈ P.E, k < π.symm (erow X (π k) c e) := fun e he ↦ by
        rw [← erow_permRows]; exact hlate e he
      by_cases hT : Set.InjOn (erow (permRows π X) k c) (P.T : Set (Fin K × Fin K))
      · have hT' : Set.InjOn (erow X (π k) c) (P.T : Set (Fin K × Fin K)) := by
          intro e he e' he' h
          exact hT he he' (by rw [erow_permRows, erow_permRows, h])
        refine mem_union_left _ ?_
        by_cases hex : ∃ g ∈ P.T, erow X (π k) c P.f = erow X (π k) c g
        · obtain ⟨g, hg, hfg⟩ := hex
          exact mem_union_right _ (mem_biUnion.2 ⟨g, hg, mem_filter.2 ⟨mem_univ _,
            mem_filter.2 ⟨mem_univ _, hinj, hT', hfg⟩, hlate'⟩⟩)
        · push Not at hex
          refine mem_union_left _ (mem_filter.2 ⟨mem_univ _,
            mem_filter.2 ⟨mem_univ _, hinj, ?_⟩, hlate'⟩)
          intro e he e' he' h
          rcases mem_insert.1 (mem_coe.1 he) with rfl | he
          · rcases mem_insert.1 (mem_coe.1 he') with rfl | he'
            · rfl
            · exact absurd h (hex e' he')
          · rcases mem_insert.1 (mem_coe.1 he') with rfl | he'
            · exact absurd h.symm (hex e he)
            · exact hT' (mem_coe.2 he) (mem_coe.2 he') h
      · exact mem_union_right _ (mem_filter.2 ⟨hc, hT⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _)) _
  have hA : ∑ π, a π ≤ n.factorial * d ^ (t + 1) := by
    have h := perm_count X k P.E (P.DA X) (t + 1) fun p hp ↦ by
      obtain ⟨-, hinj, hE⟩ := mem_filter.1 hp
      refine ⟨?_, fun hm ↦ ?_⟩
      · rw [card_image_of_injOn hE, Pattern.E, card_insert_of_notMem P.hfT]
      · obtain ⟨e, he, h⟩ := mem_image.1 hm
        exact erow_ne X p.1 hinj (P.ne_of_mem he) h
    have h2 := h.trans (Nat.mul_le_mul_left _ (P.card_DA_le X))
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hn (t + 1 + 1))
    refine h2.trans (le_of_eq ?_)
    ring
  have hG : ∀ g ∈ P.T, n ^ 2 * ∑ π, γ g π
      ≤ n.factorial * (d ^ t * (n ^ 2 + 4 * intercalates X.1)) := by
    intro g hg
    have h := perm_count X k P.E (P.DG X g) t fun p hp ↦ by
      obtain ⟨-, hinj, hT, hfg⟩ := mem_filter.1 hp
      have himg : P.E.image (erow X p.1 p.2) = P.T.image (erow X p.1 p.2) := by
        rw [Pattern.E, image_insert, insert_eq_of_mem]
        rw [hfg]
        exact mem_image_of_mem _ hg
      refine ⟨?_, fun hm ↦ ?_⟩
      · rw [himg, card_image_of_injOn hT]
      · obtain ⟨e, he, h⟩ := mem_image.1 hm
        exact erow_ne X p.1 hinj (P.ne_of_mem he) h
    have h2 := h.trans (Nat.mul_le_mul_left _ (P.card_DG_le X hg))
    have ht1 : t = t - 1 + 1 := by
      have := card_pos.2 ⟨g, hg⟩
      omega
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hn (t - 1))
    calc n ^ (t - 1) * (n ^ 2 * ∑ π, γ g π) = n ^ (t + 1) * ∑ π, γ g π := by
          conv_rhs => rw [ht1]
          ring
      _ ≤ _ := h2
      _ = n ^ (t - 1) * (n.factorial * (d ^ t * (n ^ 2 + 4 * intercalates X.1))) := by
          conv_lhs => rw [show n ^ (t + 1) = n ^ (t - 1) * n ^ 2 by
            conv_lhs => rw [ht1]
            ring]
          ring
  have hB : ∑ π, b π ≤ n.factorial * (t ^ 2 * (n * d ^ (t - 1))) := by
    refine (sum_le_sum fun π _ ↦ card_copies_not_injOn P (permRows π X) k).trans ?_
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  calc n ^ 2 * ∑ π : Equiv.Perm (Fin n), (copies P (permRows π X) k).card
      ≤ n ^ 2 * ∑ π, (a π + ∑ g ∈ P.T, γ g π + b π) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun π _ ↦ hsplit π)
    _ = n ^ 2 * ∑ π, a π + ∑ g ∈ P.T, n ^ 2 * ∑ π, γ g π + n ^ 2 * ∑ π, b π := by
        rw [sum_add_distrib, sum_add_distrib, sum_comm, mul_add, mul_add, mul_sum (s := P.T)]
    _ ≤ n ^ 2 * (n.factorial * d ^ (t + 1))
          + ∑ _g ∈ P.T, n.factorial * (d ^ t * (n ^ 2 + 4 * intercalates X.1))
          + n ^ 2 * (n.factorial * (t ^ 2 * (n * d ^ (t - 1)))) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hA) (sum_le_sum hG))
          (Nat.mul_le_mul_left _ hB)
    _ = _ := by
        rw [sum_const, smul_eq_mul]
        ring

/-- **Lemma "patcount"**: the number of copies of a pattern in the row `k`, summed over the
Latin squares. With `d = n - k` and `t = |T|` (for a tree, `t + 1` is the number of vertices):
at most `(d^(t+1) + t d^t + t^2 n d^(t-1)) L_n + 4 t d^t / n^2 ∑_X I(X)`. -/
theorem sum_copies_le (P : Pattern K) (k : Fin n) :
    ∑ X : Rect n n, ((copies P X k).card : ℝ)
      ≤ (((n - k : ℕ) : ℝ) ^ (P.T.card + 1) + P.T.card * ((n - k : ℕ) : ℝ) ^ P.T.card
          + (P.T.card : ℝ) ^ 2 * (n * ((n - k : ℕ) : ℝ) ^ (P.T.card - 1))) * Erdos725.L n n
        + 4 * P.T.card * ((n - k : ℕ) : ℝ) ^ P.T.card / (n : ℝ) ^ 2
          * ∑ X : Rect n n, (intercalates X.1 : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos k
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hL : (Erdos725.L n n : ℝ) = Fintype.card (Rect n n) := by
    rw [show Erdos725.L n n = Fintype.card (Rect n n) from Nat.card_eq_fintype_card]
  have h : ∀ X : Rect n n, (n : ℝ) ^ 2 * ∑ π : Equiv.Perm (Fin n),
      ((copies P (permRows π X) k).card : ℝ)
      ≤ n.factorial * ((n : ℝ) ^ 2 * (((n - k : ℕ) : ℝ) ^ (P.T.card + 1)
          + P.T.card * ((n - k : ℕ) : ℝ) ^ P.T.card
          + (P.T.card : ℝ) ^ 2 * (n * ((n - k : ℕ) : ℝ) ^ (P.T.card - 1)))
        + 4 * P.T.card * ((n - k : ℕ) : ℝ) ^ P.T.card * intercalates X.1) := fun X ↦ by
    exact_mod_cast sum_perm_copies_le P X k
  refine le_of_mul_le_mul_left ?_ (mul_pos hf (pow_pos hn 2))
  calc (n.factorial : ℝ) * (n : ℝ) ^ 2 * ∑ X : Rect n n, ((copies P X k).card : ℝ)
      = (n : ℝ) ^ 2 * ((n.factorial : ℝ) * ∑ X : Rect n n, ((copies P X k).card : ℝ)) := by ring
    _ = ∑ X : Rect n n, (n : ℝ) ^ 2 * ∑ π : Equiv.Perm (Fin n),
          ((copies P (permRows π X) k).card : ℝ) := by
        rw [sum_rect_eq_sum_perm, mul_sum]
    _ ≤ _ := sum_le_sum fun X _ ↦ h X
    _ = _ := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hL]
        field_simp

end LatinAsymptotics
