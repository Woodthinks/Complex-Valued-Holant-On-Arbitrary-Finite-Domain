import Framework.OpenMap
import Framework.Spaces
import Holant.Regular

/-! Every covariant in the actual span is a regular function of the rotated input. Full binary span recovers every quadratic product of entries of the orthogonal matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
noncomputable section
namespace Holant.Framework.Frames
open Matrix Interpolation

variable {B D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)

abbrev Coord := Σ i : Fin F.count, Fin (F.arity i) → D
abbrev Point := Coord F → ℂ

def point (U : Matrix D D ℂ) : Point F :=
  fun t => act U (F.entry t.1) t.2

def orbit := {y : Point F | ∃ U : Matrix D D ℂ, U*Uᵀ=1 ∧ point F U=y}

def refill (y : Point F) : (l : F.Label) → (Fin (F.degree l) → D) → ℂ
  | none => F.table none
  | some i => fun z => y ⟨i,z⟩

theorem changed {U : Matrix D D ℂ} (h : U*Uᵀ=1) :
    refill F (point F U) = Bond.change F.table U := by
  funext i z
  cases i
  · change (if z (0:Fin 2)=z (1:Fin 2) then (1:ℂ) else 0) =
      ∑ w : Fin 2 → D, (if w 0=w 1 then 1 else 0)*∏ j, U (w j) (z j)
    have q : Uᵀ*U=1 := (mul_eq_one_comm_of_card_eq D D ℂ rfl).mp h
    rw [← (finTwoArrowEquiv D).symm.sum_comp,Fintype.sum_prod_type]
    simp only [Fin.prod_univ_two,ite_mul,one_mul,zero_mul]
    rw [← one_apply,← q,mul_apply]
    simp
  · rfl

variable [Fintype B] [DecidableEq B]

omit [Fintype B] [DecidableEq B] in
theorem coordinates (G : Diagram F B) (x : B → D) :
    Regular (fun y => G.graph.eval (refill F y) x) := by
  have t (i) (z) : Regular (fun y => refill F y i z) := by
    cases i
    · exact Regular.const _
    · exact Regular.var _
  exact Regular.sum (fun _ => Regular.prod fun _ => t _ _)

theorem accessor (f : (B → D) → ℂ) (a : f ∈ Spaces.on F B) (x : B → D) :
    ∃ g : Point F → ℂ, Regular g ∧ ∀ U : Matrix D D ℂ, U*Uᵀ=1 → g (point F U)=act U f x := by
  induction a using Submodule.span_induction with
  | mem t h =>
    obtain ⟨T,rfl⟩ := h
    refine ⟨_,coordinates F T x,fun U k => ?_⟩
    rw [changed F k,open_map _ k];rfl
  | zero =>
    exact ⟨_,Regular.const 0,fun _ _ => by simp [act]⟩
  | add f g _ _ h k =>
    obtain ⟨l,q,a⟩ := h
    obtain ⟨m,r,b⟩ := k
    refine ⟨_,q.add r,fun U p => ?_⟩
    rw [a _ p,b _ p]
    simp [act,add_mul,Finset.sum_add_distrib]
  | smul c f _ h =>
    obtain ⟨l,q,a⟩ := h
    refine ⟨_,(Regular.const c).mul q,fun U p => ?_⟩
    rw [a _ p]
    simp [act,Finset.mul_sum,mul_assoc]

variable (h : Spaces.on F (Fin 2)=⊤)
include h

theorem quadratic (i j s t : D) :
    ∃ g : Point F → ℂ, Regular g ∧ ∀ U : Matrix D D ℂ, U*Uᵀ=1 → g (point F U)=U i j*U s t := by
  let f := fun x : Fin 2 → D => if x=![i,s] then (1:ℂ) else 0
  obtain ⟨g,a,b⟩ := accessor F f (by rw [h];exact Submodule.mem_top) ![j,t]
  refine ⟨_,a,fun U p => ?_⟩
  rw [b _ p]
  simp [act,f,ite_mul,Fin.prod_univ_two]

end Holant.Framework.Frames
