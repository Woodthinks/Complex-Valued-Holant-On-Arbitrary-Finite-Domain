import Holant.ChannelFlagOperator
import Holant.MachineWeylTensor
import Holant.PackedBlockSum

/-! A physical sector is the trace of a tensor with one block
projection inserted on each wire. A paired change of basis transports
those projections and preserves this trace in every characteristic. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Holant.Channel.Filtration.Packed
open Matrix Physical Oracle.Chart.Weyl
open scoped Classical

variable {C D K : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Field K]

def operator (f : Tensor K C D) : Matrix (C → D) (C → D) K :=
  Matrix.of fun x y => f (pairOf.symm (x,y))

def sectorTrace (E : C → Matrix D D K) (f : Tensor K C D) : K :=
  (kron E * operator f).trace

theorem operator_act (g : Group K C D) (f : Tensor K C D) :
    operator (act g f) =
      kron (fun c => (g c).val) * operator f * kron (fun c => (g c).inv) := by
  ext x z
  simp only [operator,Matrix.of_apply,act]
  rw [← pairOf.symm.sum_comp,Fintype.sum_prod_type]
  have h (u v : C → D) : kernel g (pairOf.symm (x,z)) (pairOf.symm (u,v)) =
    (∏ c,(g c).val (x c) (u c)) * (∏ c,(g c).inv (v c) (z c)) := by
    simp only [kernel,Fintype.prod_prod_type,Fintype.prod_bool,Fiber.entry,pairOf,
      Equiv.coe_fn_symm_mk,ite_true,Bool.false_eq_true,ite_false,Finset.prod_mul_distrib,mul_comm]
  simp only [h,kron,Matrix.mul_apply,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => mul_right_comm _ _ _

theorem sectorTrace_act (g : Group K C D) (E : C → Matrix D D K) (f : Tensor K C D) :
    sectorTrace E (act g f) =
      sectorTrace (fun c => (g c).inv * E c * (g c).val) f := by
  rw [sectorTrace,operator_act,← Matrix.mul_assoc,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,sectorTrace,← kron_mul,← kron_mul]

omit [DecidableEq D] in
theorem sectorTrace_map {L : Type} [Field L] (j : K →+* L)
    (E : C → Matrix D D K) (f : Tensor K C D) :
    sectorTrace (fun c => (E c).map j) (fun x => j (f x)) = j (sectorTrace E f) := by
  have he : kron (fun c => (E c).map j) = (kron E).map j := by
    ext x y
    simp only [kron,Matrix.of_apply,Matrix.map_apply,map_prod]
  have hf : operator (fun x => j (f x)) = (operator f).map j := rfl
  rw [sectorTrace,he,hf,← Matrix.map_mul,sectorTrace,← AddMonoidHom.map_trace]

variable {B : C → Type} [∀ c,Fintype (B c)]

omit [∀ c, Fintype (B c)] in
theorem sectorTrace_diagonal (label : ∀ c,D → B c) (b : ∀ c,B c) (f : Tensor K C D) :
    sectorTrace (fun c => Matrix.diagonal (fun a => if label c a = b c then 1 else 0)) f =
      fibreValue label f b := by
  classical
  let weight (x : C → D) : K := ∏ c, if label c (x c) = b c then 1 else 0
  have he : kron (fun c => Matrix.diagonal (fun a => if label c a = b c then (1 : K) else 0)) =
      Matrix.diagonal weight := by
    ext x y
    by_cases h : x = y
    · subst y
      simp only [kron,Matrix.of_apply,Matrix.diagonal_apply_eq,weight]
    · obtain ⟨c,hc⟩ := Function.ne_iff.mp h
      simp only [kron,Matrix.of_apply,Matrix.diagonal_apply_ne _ h]
      exact Finset.prod_eq_zero (Finset.mem_univ c) (Matrix.diagonal_apply_ne _ hc)
  have hw (x : C → D) : weight x = if labelRow label x = b then 1 else 0 := by
    by_cases h : labelRow label x = b
    · have hg (c : C) : label c (x c) = b c := congrFun h c
      simp [weight,h,hg]
    · obtain ⟨c,hc⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc)
  unfold sectorTrace
  rw [he,Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.diagonal_mul,operator,Matrix.of_apply,hw,
    ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter]
  calc
    _ = ∑ x : {x : C → D // labelRow label x = b}, f (pairOf.symm (x.val,x.val)) :=
      Finset.sum_subtype _ (fun x => by simp) (fun x : C → D => f (pairOf.symm (x,x)))
    _ = fibreValue label f b := by
      rw [← (fibreRows label b).sum_comp,fibreValue]
      refine Finset.sum_congr (by ext x; simp) ?_
      intro x _
      apply congrArg f
      funext p
      obtain ⟨c,_|_⟩ := p <;> rfl

omit [∀ c, Fintype (B c)] in
theorem fibreValue_act {J : C → Type} [∀ c,Fintype (J c)]
    (label : ∀ c,D → B c) (name : ∀ c,D → J c) (b : ∀ c,B c) (a : ∀ c,J c)
    (g : Group K C D) (f : Tensor K C D)
    (eq : ∀ c,(g c).inv * Matrix.diagonal (fun x => if name c x = a c then 1 else 0) * (g c).val =
      Matrix.diagonal (fun x => if label c x = b c then 1 else 0)) :
    fibreValue name (act g f) a = fibreValue label f b := by
  rw [← sectorTrace_diagonal,sectorTrace_act]
  simp only [eq,sectorTrace_diagonal]

end Holant.Channel.Filtration.Packed
