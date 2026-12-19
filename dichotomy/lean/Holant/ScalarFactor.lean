import Holant.ScalarPeel

/-! Products on a full classical support. All factors are available
tables in the original family. The exponent bound depends only on
the arity and the number of possible tuples. -/
set_option autoImplicit false
noncomputable section
namespace Holant.ClassicalSum
open Finset Transitions
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq
namespace Scalar
variable {σ I : Type} {D : σ → Type} [∀ t, Fintype (D t)]
    [Fintype I] [DecidableEq I] {s : I → σ} {T : Family D}
    {f g : Tuple D s → ℂ}


def cost (k : ℕ) := k.factorial * k ^ k

def Factors (T : Family D) (s : I → σ) (f : Tuple D s → ℂ) (n : ℕ)
    (u : I → Tuple D s → ℂ) :=
  (∀ i, T.has s (u i)) ∧ (∀ i, Single i (u i)) ∧ (∀ i x, u i x ≠ 0) ∧
    ∀ x, f x ≠ 0 → f x ^ n = ∏ i, u i x

theorem Factors.attach {m n : ℕ} {u : I → Tuple D s → ℂ}
    (i : I) (ha : ∀ x, f x ≠ 0 → f x ^ m = g x)
    (hg : T.has s g) (h : FlatRows i g) (hr : ∀ x, row i g x ≠ 0)
    (hu : Factors T s (peel i g) n u) :
    ∃ v, Factors T s f (m*n) v := by
  let q (j : I) (x : Tuple D s) := if j = i then (row i g x) ^ n else 1
  refine ⟨fun j x => q j x * u j x,fun j => T.mul ?_ (hu.1 j),?_,?_,?_⟩
  · by_cases hj : j = i
    · simpa [q,hj] using T.toTables.powers (row_has i hg) n
    simpa [q,hj] using T.one s
  · intro j x y he
    simp only [hu.2.1 j x y he]
    by_cases hj : j = i
    · subst j
      simp only [q,single_row i (f := g) x y he]
    simp [q,hj]
  · intro j x
    apply mul_ne_zero _ (hu.2.2.1 j x)
    unfold q
    split
    · exact pow_ne_zero _ (hr x)
    exact one_ne_zero
  intro x hx
  have hx' : g x ≠ 0 := (ha x hx) ▸ pow_ne_zero _ hx
  have hv := peel_spec i h hr hx'
  have hv' : peel i g x ≠ 0 := hv.symm ▸ div_ne_zero hx' (hr x)
  rw [pow_mul,ha x hx,prod_mul_distrib,← hu.2.2.2 x hv',hv,div_pow]
  have he : ∏ j, q j x = row i g x ^ n := by simp [q]
  rw [he,mul_div_cancel₀ _ (pow_ne_zero _ (hr x))]

variable [Nonempty I]

theorem factors_base (ht : T.has s f) (hf : Full f) (hd : Depends ∅ f) :
    ∃ u, Factors T s f 1 u := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hc (x y) : f x = f y := hd _ _ (by simp)
  have hn (x) : f x ≠ 0 := by
    obtain ⟨y,_,hy⟩ := hf i (x i)
    rwa [hc x y]
  refine ⟨fun j x => if j = i then f x else 1,?_,?_,?_,?_⟩
  · intro j
    by_cases h : j = i
    · simpa [h] using ht
    simpa [h] using T.one s
  · intro j x y _
    simp only [hc x y]
  · intro j x
    dsimp only
    split
    · exact hn x
    exact one_ne_zero
  intro x _
  simp

theorem factors (ht : T.has s f) (hf : Full f) (J : Finset I) (hd : Depends J f) :
    ∃ n : ℕ, 0 < n ∧ n ≤ cost (Fintype.card (Tuple D s)) ^ J.card ∧
      ∃ u, Factors T s f n u := by
  induction J using Finset.induction_on generalizing f with
  | empty => exact ⟨1,one_pos,by simp,factors_base ht hf hd⟩
  | @insert i J hi ih =>
    let k := Fintype.card (Tuple D s)
    let a := k.factorial
    obtain ⟨b,hb,hb',hr⟩ := common_row i (hf.power a)
    let g := fun x => (f x ^ a) ^ b
    have hg : T.has s g := T.toTables.powers (T.toTables.powers ht a) b
    have h : FlatRows i g := FlatRows.power i (flat_rows i ht) hb
    have hd' : Depends (insert i J) g := fun x y he => by simp only [g,hd x y he]
    obtain ⟨n,hn,hn',u,hu⟩ := ih (peel_has i hg)
      (peel_full i h hr ((hf.power a).power b)) (peel_dep i hd')
    refine ⟨a*b*n,Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hb) hn,?_,
      Factors.attach i (fun x _ => pow_mul (f x) a b) hg h hr hu⟩
    rw [Finset.card_insert_of_notMem hi,pow_succ',cost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left a hb') hn'

theorem full_product (ht : T.has s f) (hf : Full f) :
    ∃ n : ℕ, 0 < n ∧ n ≤ cost (Fintype.card (Tuple D s)) ^ Fintype.card I ∧
      ∃ u, Factors T s f n u :=
  by simpa only [card_univ] using factors ht hf univ (fun x y he =>
    congrArg f (funext fun i => he i (mem_univ _)))

end Scalar
end Holant.ClassicalSum
