import Holant.ScalarMoment

/-! Sums over a named label. Every other coordinate remains in the
ambient table, so the same typed wiring operations apply recursively. -/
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

variable (i : I)
def row (i : I) (f : Tuple D s → ℂ) (x : Tuple D s) :=
  ∑ y : Tuple D s with y i = x i, f y

def Full (f : Tuple D s → ℂ) : Prop :=
  ∀ (i : I) (a : D (s i)), ∃ y, y i = a ∧ f y ≠ 0

def Single (i : I) (f : Tuple D s → ℂ) : Prop :=
  ∀ x y, x i = y i → f x = f y

theorem single_row : Single i (row i f) := by
  intro x y h
  simp [row,h]

theorem row_has (hf : T.has s f) : T.has s (row i f) := by
  let l := (univ.erase i).toList
  have e : eliminate f l = row i f := by
    funext x
    rw [eliminate_fiber _ _ (Finset.nodup_toList _)]
    have he : fiberRows x l = univ.filter (fun y : Tuple D s => y i = x i) := by
      ext y
      simp [mem_fiber,l]
    rw [he]
    rfl
  rw [← e]
  exact eliminates hf _

omit [DecidableEq I] [Fintype I] [∀ t, Fintype (D t)] in
theorem Full.power (h : Full f) (m : ℕ) : Full (fun x => f x ^ m) := by
  intro i a
  obtain ⟨y,hy,hz⟩ := h i a
  exact ⟨y,hy,pow_ne_zero m hz⟩

theorem common_row (h : Full f) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card (Tuple D s) ^ Fintype.card (Tuple D s) ∧
      ∀ x, row i (fun y => f y ^ n) x ≠ 0 := by
  let A (x y : Tuple D s) := if y i = x i then f y else 0
  have hA (x : Tuple D s) : ∃ y, A x y ≠ 0 := by
    obtain ⟨y,hy,hz⟩ := h i (x i)
    exact ⟨y,by simp [A,hy,hz]⟩
  obtain ⟨n,hn,hb,he⟩ := simultaneous A hA
  refine ⟨n,hn,hb,fun x => ?_⟩
  simpa [row,Finset.sum_filter,A,ite_pow,zero_pow hn.ne'] using he x

end Scalar
end Holant.ClassicalSum
