import Framework.Budget

/-! Addition of the billed input counts under bilinear composition.
The linear span is taken only after fixing the count. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Cost
open Spaces
variable {D A B C : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
variable {free : Set (Diagram F Bool)} {m n : ℕ}

theorem paired [Fintype A] [DecidableEq A] {f : Table (D × D) (A ⊕ B)} {g : Table (D × D) (A ⊕ C)}
    (a : f ∈ layer free m _) (b : g ∈ layer free n _) : pair f g ∈ layer free (m+n) _ := by
  induction a, b using Submodule.span_induction₂ with
  | mem_mem f g p q =>
    obtain ⟨G,i,rfl⟩ := p
    obtain ⟨H,j,rfl⟩ := q
    rw [twin_join]
    exact member (.glue i j)
  | zero_left g _ =>
    rw [show pair (0 : Table (D × D) (A ⊕ B)) g=0 by ext; simp [pair]]
    exact (layer free (m+n) _).zero_mem
  | zero_right f _ =>
    rw [show pair f (0 : Table (D × D) (A ⊕ C))=0 by ext; simp [pair]]
    exact (layer free (m+n) _).zero_mem
  | add_left f g h _ _ _ p q =>
    rw [show pair (f+g) h=pair f h+pair g h by ext; simp [pair,add_mul,Finset.sum_add_distrib]]
    exact (layer free (m+n) _).add_mem p q
  | add_right f g h _ _ _ p q =>
    rw [show pair f (g+h)=pair f g+pair f h by ext; simp [pair,mul_add,Finset.sum_add_distrib]]
    exact (layer free (m+n) _).add_mem p q
  | smul_left z f g _ _ p =>
    rw [show pair (z • f) g=z • pair f g by ext; simp [pair,Finset.mul_sum,mul_assoc]]
    exact (layer free (m+n) _).smul_mem _ p
  | smul_right z f g _ _ p =>
    rw [show pair f (z • g)=z • pair f g by ext; simp [pair,Finset.mul_sum,mul_left_comm]]
    exact (layer free (m+n) _).smul_mem _ p

theorem product {f : Table (D × D) A} {g : Table (D × D) B}
    (h : f ∈ layer free m A) (k : g ∈ layer free n B) : prod f g ∈ layer free (m+n) _ := by
  let e : A ≃ Empty ⊕ A := (Equiv.emptySum _ _).symm
  let t : B ≃ Empty ⊕ B := (Equiv.emptySum _ _).symm
  have l := paired (rename_mem h e) (rename_mem k t)
  have p : pair (fun x => f (x ∘ e)) (fun x => g (x ∘ t)) = prod f g := by
    funext x
    rw [pair,Fintype.sum_unique]
    rfl
  rwa [p] at l

variable [Fintype A] [DecidableEq A]

theorem apply_mem {f : Table (D × D) A} {g : Table (D × D) (A ⊕ B)}
    (h : f ∈ layer free m _) (k : g ∈ layer free n _) : Spaces.apply f g ∈ layer free (m+n) _ := by
  let e : A ≃ A ⊕ Empty := (Equiv.sumEmpty _ _).symm
  exact rename_mem (paired (rename_mem h e) k) (Equiv.emptySum Empty B)

theorem erase {f : Table (D × D) B} {g h : Table (D × D) A} (m : prod g f ∈ layer free n _) (e : h ∈ layer free 0 _)
    (nz : ∑ z, h z * g z ≠ 0) : f ∈ layer free n B := by
  have p := apply_mem e m
  have s : Spaces.apply h (prod g f) = (∑ z, h z * g z) • f := by
    funext x
    simp only [Spaces.apply,prod,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
    rfl
  rw [s] at p
  rw [zero_add] at p
  exact ((layer _ _ _).smul_mem_iff nz).mp p

end Holant.Framework.Cost
