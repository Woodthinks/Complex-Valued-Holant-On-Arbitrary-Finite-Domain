import Holant.Regular
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Fixed-degree substitution needs only polynomially many coordinates.
A greedy extension by one generator provides short spanning words. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Interpolation

open Module Submodule

section Histograms

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def histogram (x : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Fintype.card {j // x j = i}, Nat.lt_succ_of_le (by
    simpa using Fintype.card_subtype_le (fun j => x j = i))⟩

def monomials (n : ℕ) (v : I → ℂ) (a : I → Fin (n+1)) : ℂ := ∏ i, v i ^ (a i).val

def reexpand (I : Type) [DecidableEq I] (n : ℕ) :
    ((I → Fin (n+1)) → ℂ) →ₗ[ℂ] ((Fin n → I) → ℂ) where
  toFun f y := f (histogram y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reexpand_monomials (v : I → ℂ) :
    reexpand I n (monomials n v) = power n v := by
  funext y
  change monomials n v (histogram y) = _
  simpa only [Finset.prod_const,Finset.card_univ,monomials,histogram,power] using
    Fintype.prod_fiberwise' y v

omit [DecidableEq I] in
theorem layer_bound (S : Set (I → ℂ)) (n : ℕ) :
    finrank ℂ (layer S n) ≤ (n+1) ^ Fintype.card I := by
  classical
  have he : layer S n ≤ LinearMap.range (reexpand I n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,_,rfl⟩
    exact ⟨monomials n v,reexpand_monomials v⟩
  refine (Submodule.finrank_mono he).trans ((reexpand I n).finrank_range_le.trans ?_)
  rw [Module.finrank_pi,Fintype.card_fun,Fintype.card_fin]

end Histograms

section Greedy
variable {A V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (w : List A → V)

def reached (s : Finset (List A)) := Submodule.span ℂ (w '' (s : Set (List A)))

omit [FiniteDimensional ℂ V] in
theorem mem_reached {s : Finset (List A)} {x : List A} (h : x ∈ s) :
    w x ∈ reached w s := subset_span (Set.mem_image_of_mem w h)

omit [FiniteDimensional ℂ V] in
theorem reach_le (s : Finset (List A)) : reached w s ≤ Submodule.span ℂ (Set.range w) :=
  Submodule.span_mono (Set.image_subset_range _ _)

omit [FiniteDimensional ℂ V] in
theorem reach_complete (hstep : ∀ a : A, ∃ L : Module.End ℂ V, ∀ y, L (w y) = w (a :: y))
    (s : Finset (List A)) (empty : w [] ∈ reached w s)
    (next : ∀ y ∈ s, ∀ a, w (a :: y) ∈ reached w s) :
    reached w s = Submodule.span ℂ (Set.range w) := by
  apply le_antisymm (reach_le w s)
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  change w y ∈ reached w s
  induction y with
  | nil => exact empty
  | cons a y ih =>
    obtain ⟨L,hL⟩ := hstep a
    have h : reached w s ≤ (reached w s).comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z,hz,rfl⟩
      rw [SetLike.mem_coe,mem_comap,hL]
      exact next z hz a
    rw [← hL]
    exact h ih

theorem short_words (hstep : ∀ a : A, ∃ L : Module.End ℂ V, ∀ y, L (w y) = w (a :: y))
    {N : ℕ} (hN : finrank ℂ (Submodule.span ℂ (Set.range w)) ≤ N) :
    ∃ s : Finset (List A), s.card ≤ N ∧ (∀ y ∈ s, y.length ≤ N) ∧
      reached w s = Submodule.span ℂ (Set.range w) := by
  classical
  by_contra! hn
  have aux (k : ℕ) (hk : k ≤ N+1) :
      ∃ s : Finset (List A), s.card ≤ k ∧ (∀ y ∈ s, y.length ≤ k) ∧
      k ≤ finrank ℂ (reached w s) := by
    induction k with
    | zero => exact ⟨∅,by simp, by simp, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨s,hc,hl,hd⟩ := ih (by omega)
      have hn' := hn s (hc.trans (by omega)) (fun y hy => (hl y hy).trans (by omega))
      have he : ∃ x : List A, x.length ≤ k+1 ∧ w x ∉ reached w s := by
        by_contra! hm
        exact hn' (reach_complete w hstep s (hm [] (by simp))
          fun y hy a => hm (a::y) (by simpa using hl y hy))
      obtain ⟨x,hx,hnot⟩ := he
      have hmem : w x ∈ reached w (insert x s) := mem_reached w (Finset.mem_insert_self _ _)
      have hlt : reached w s < reached w (insert x s) :=
        lt_of_le_not_ge (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr
          (Finset.subset_insert _ _)))) fun h => hnot (h hmem)
      refine ⟨insert x s,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc), ?_,
        Nat.succ_le_of_lt (lt_of_le_of_lt hd (Submodule.finrank_lt_finrank_of_lt hlt))⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hx
      · exact (hl y hy).trans (by omega)
  obtain ⟨s,_,_,hd⟩ := aux (N+1) le_rfl
  exact Nat.not_succ_le_self N (hd.trans ((Submodule.finrank_mono (reach_le w s)).trans hN))

end Greedy
end Holant.Interpolation
