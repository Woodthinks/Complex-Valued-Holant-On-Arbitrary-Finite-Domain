import Holant.ScalarBookDisplay

/-! Expanding displayed local rows on a closed cover turns the physical
trace into the matching sum of the virtual rows. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Many.Local
open Matrix Finset Pauli.Change Channel.Filtration.Controlled
open scoped Classical

variable {E V D : Type} {I : V → Type} [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ E × Bool)

theorem spin_cover_trace {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (edge : E → Equiv.Perm Ω) (U : (Σ v, I v) → Channel.Op D)
    (hU : ∀ p, (U p)ᴴ * U p = 1)
    (hd : ∀ e, U (pin.symm (e,true)) = (U (pin.symm (e,false)))ᴴᵀ)
    (f : ∀ p : Ω × V, (I p.2 → D) → ℂ) :
    trace (tensor (liftPin pin edge)
      (fun p => kron (fun i => U ⟨p.2,i⟩) *ᵥ f p)) =
        trace (tensor (liftPin pin edge) f) := by
  let R : Many.Group (Ω × E) D := fun e =>
    ⟨U (pin.symm (e.2,false)),(U (pin.symm (e.2,false)))ᴴ,
      mul_eq_one_comm.mp (hU _),hU _⟩
  let p := liftPin pin edge
  have he (v : Ω × V) (x y : I v.2 → D) (i : I v.2) :
      (if (p ⟨v,i⟩).2 then (R (p ⟨v,i⟩).1).inv (y i) (x i)
        else (R (p ⟨v,i⟩).1).val (x i) (y i)) = U ⟨v.2,i⟩ (x i) (y i) := by
    let q := pin ⟨v.2,i⟩
    change (if q.2 then (U (pin.symm (q.1,false)))ᴴ (y i) (x i)
      else U (pin.symm (q.1,false)) (x i) (y i)) = _
    have ha : pin.symm (q.1,q.2) = ⟨v.2,i⟩ := pin.symm_apply_apply _
    cases h : q.2
    · rw [ite_eq_right (by decide)]
      rw [h] at ha
      rw [ha]
    · rw [ite_eq_left (by decide)]
      rw [h] at ha
      rw [← ha,hd]
      rfl
  have hf : (fun v => kron (fun i => U ⟨v.2,i⟩) *ᵥ f v) = act p R f := by
    funext v y
    change (∑ x, (∏ i, U ⟨v.2,i⟩ (y i) (x i)) * f v x) = _
    unfold act
    simp_rw [he]
  rw [hf,tensor_act,Many.act,Matrix.trace_mul_comm,← Matrix.mul_assoc,Units.inv_val,Matrix.one_mul]

variable {X : V → Type} [∀ v, Fintype (X v)]
  (j : ∀ v, X v ↪ (I v → D)) (f : ∀ v, X v → ℂ)

def endpoint (x : ∀ v, X v) (e : E) (b : Bool) : D :=
  let p := pin.symm (e,b)
  j p.1 (x p.1) p.2

omit [∀ v, DecidableEq (I v)] in
theorem trace_incidence_matching :
    trace (tensor pin (fun v => inc ℂ (j v) *ᵥ f v)) =
      ∑ x : ∀ v, X v, (∏ v, f v (x v)) *
        ∏ e, if endpoint pin j x e false = endpoint pin j x e true then 1 else 0 := by
  let kernel (x : ∀ v, X v) (z : E → D) := ∏ v, inc ℂ (j v) (layout pin (z,z) v) (x v)
  have hkernel (x : ∀ v, X v) (z : E → D) :
      kernel x z = ∏ e, ∏ b : Bool, if z e = endpoint pin j x e b then 1 else (0 : ℂ) := by
    have fact (v : V) : inc ℂ (j v) (layout pin (z,z) v) (x v) =
        ∏ i, if z (pin ⟨v,i⟩).1 = j v (x v) i then 1 else (0 : ℂ) := by
      have hv (i : I v) : layout pin (z,z) v i = z (pin ⟨v,i⟩).1 := by simp [layout]
      change (if layout pin (z,z) v = j v (x v) then 1 else 0) = _
      by_cases h : layout pin (z,z) v = j v (x v)
      · rw [ite_eq_left h,Finset.prod_eq_one (fun i _ => ite_eq_left ((hv i).symm.trans (congrFun h i)))]
      · rw [ite_eq_right h]
        obtain ⟨i,hi⟩ := Function.ne_iff.mp h
        exact (Finset.prod_eq_zero (mem_univ i) (ite_eq_right (hv i ▸ hi))).symm
    let l (u : Σ v,I v) : ℂ := if z (pin u).1 = j u.1 (x u.1) u.2 then 1 else 0
    let r (u : E × Bool) : ℂ := if z u.1 = endpoint pin j x u.1 u.2 then 1 else 0
    simp only [kernel,fact]
    change (∏ v, ∏ i, l ⟨v,i⟩) = ∏ e, ∏ b, r (e,b)
    rw [← Fintype.prod_sigma l,← Fintype.prod_prod_type r]
    apply Fintype.prod_equiv pin l r
    intro u
    have h : pin.symm ((pin u).1,(pin u).2) = u :=
      pin.symm_apply_apply u
    have he : endpoint pin j x (pin u).1 (pin u).2 = j u.1 (x u.1) u.2 :=
      congrArg (fun q : Σ v, I v => j q.1 (x q.1) q.2) h
    simp only [l,r,he]
  have hs (x : ∀ v, X v) :
      ∑ z, kernel x z = ∏ e, if endpoint pin j x e false = endpoint pin j x e true then 1 else (0 : ℂ) := by
    let w (e : E) (d : D) := ∏ b : Bool, if d = endpoint pin j x e b then 1 else (0 : ℂ)
    simp_rw [hkernel]
    change (∑ z : E → D, ∏ e, w e (z e)) = _
    rw [← Fintype.prod_sum w]
    refine Finset.prod_congr rfl fun e _ => ?_
    unfold w
    rw [Finset.sum_eq_single_of_mem (endpoint pin j x e false) (Finset.mem_univ _)]
    · simp
    · intro d _ hd
      simp [hd]
  change (∑ z : E → D, ∏ v, (inc ℂ (j v) *ᵥ f v) (layout pin (z,z) v)) = _
  simp only [Matrix.mulVec,dotProduct,Fintype.prod_sum,Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ z, kernel x z * (∏ v, f v (x v))) = _
  rw [← Finset.sum_mul,hs,mul_comm]

end Holant.Many.Local
