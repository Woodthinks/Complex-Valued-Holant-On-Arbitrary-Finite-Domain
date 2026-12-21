import Framework.WeylCode

/-! Hamming distance for the parity-code test. No assumption about
the parity of the field degree occurs in this argument. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace Holant.Framework
open Charge BinaryCode Structure Finset
namespace BinaryCode
variable {I : Type} [Fintype I] [DecidableEq I]

def supportSet (c : I → K) := Finset.univ.filter (fun i => c i=1)

theorem reconstruct (c : I → K) : bits (supportSet c)=c := by
  funext i
  rcases bit (c i) with e|e <;> simp [bits_val,supportSet,e]

omit [DecidableEq I] in
theorem word_sum (c : I → K) : ∑ i, c i = ((supportSet c).card : K) := by
  calc
    _ = ∑ i, if c i=1 then (1:K) else 0 :=
      Finset.sum_congr rfl fun i _ => by rcases bit (c i) with h|h <;> simp [h]
    _ = _ := sum_boole _ _

theorem distance (C : Code I) (e : ∀ v ∈ C, (∑ i, v i)=0) :
    (∀ i j, i ≠ j → bits {i,j} ∉ C) ↔
      ∀ c ∈ C, c ≠ 0 → 4 ≤ (supportSet c).card := by
  constructor
  · intro h c m n
    have ev : Even (supportSet c).card := by
      rw [even_iff_two_dvd,← CharP.cast_eq_zero_iff K 2,← word_sum,e _ m]
    have pos : 0 < (supportSet c).card := by
      obtain ⟨i,t⟩ := Function.ne_iff.mp n
      exact Finset.card_pos.mpr ⟨i,by simp [supportSet,(bit (c i)).resolve_left t]⟩
    by_contra! b
    obtain ⟨i,j,k,u⟩ := card_eq_two.mp (show (supportSet c).card=2 by
      obtain ⟨_,_⟩ := ev;omega)
    exact h i j k (by rw [← u,reconstruct];exact m)
  intro h i j n t
  have z : bits {i,j} ≠ (0 : I → K) := fun a => by
    have p := congrFun a i
    simp [bits_val] at p
  have w : supportSet (bits {i,j})={i,j} := by
    ext; simp [supportSet,bits_val];tauto
  have a := h _ t z
  rw [w,card_eq_two.mpr ⟨i,j,n,rfl⟩] at a
  omega

end BinaryCode

namespace Weyl
variable {D : Type} [Field D] [Fintype D] [DecidableEq D] [CharP D 2]
variable {ψ : AddChar D ℂ} (F : Alphabet D)

theorem even_code (e : ∀ i, Even (F.arity i)) (v : D × D → K) (m : v ∈ parityCode ψ F) :
    ∑ i, v i=0 := by
  induction m using Submodule.span_induction with
  | zero => simp
  | add a b _ _ g t => simp [Finset.sum_add_distrib,g,t]
  | smul a _ _ t => simp [← Finset.mul_sum,t]
  | mem _ m =>
    obtain ⟨i,x,_,rfl⟩ := m
    simp only [total,Prod.snd_sum,Finset.sum_apply,letter,fixed,↓reduceIte]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,mem_univ,↓reduceIte,Finset.sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact (CharP.cast_eq_zero_iff K 2 _).mpr (even_iff_two_dvd.mp (e i))

theorem distance_test (h : ψ.IsPrimitive) (p : (system h).Supplied (bend (F := F)))
    (e : ∀ i, Even (F.arity i)) :
    (∀ M ∈ ordinary F, ∃ (i : D × D) (c : ℂ), M=c • W ψ i.1 i.2) ↔
      ∀ v ∈ parityCode ψ F, v ≠ 0 → 4 ≤ (supportSet v).card := by
  rw [code_test F h p,distance _ (even_code F e)]

end Weyl
end Holant.Framework
