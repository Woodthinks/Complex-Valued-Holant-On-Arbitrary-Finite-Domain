import Holant.MachineCut
import Holant.MachineChartDegree

/-!
# Finite-field projection descent

When the copy tensor is defined over the ground field, Frobenius
permutes its individual projectors. A single degree m! suffices
for every cut of at most m blocks, including the case of a complete
line resolution on a space of dimension d².
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Cut
open scoped Kronecker
variable {I X k r : Type} [Fintype I] [Fintype X] [DecidableEq X] [Field k] [Field r]
  {P : I → Matrix X X k} (u : k →+* r)

omit [Fintype I] in
theorem mapped (h : Cut P) : Cut (fun i => u.mapMatrix (P i)) := by
  constructor
  · intro i
    rw [← map_mul,h.idem]
  · intro i j ne
    rw [← map_mul,h.orth _ _ ne,map_zero]
  · intro i he
    apply h.live i
    exact Matrix.ext fun x y => u.injective (by
      rw [Matrix.zero_apply,map_zero]
      exact congrArg (fun M : Matrix X X r => M x y) he)

theorem copy_map (P : I → Matrix X X k) :
    u.mapMatrix (copy P) = copy (fun i => u.mapMatrix (P i)) := by
  rw [copy,copy,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext ⟨a,b⟩ ⟨c,d⟩
  exact map_mul u _ _

omit [Fintype I] in
theorem reflected (P : I → Matrix X X k) (h : Cut (fun i => u.mapMatrix (P i))) :
    Cut P := by
  have inj : Function.Injective (u.mapMatrix (m := X)) :=
    fun _ _ he => Matrix.ext fun i j =>
      u.injective (congrArg (fun M : Matrix X X r => M i j) he)
  constructor
  · intro i
    apply inj
    rw [map_mul,h.idem]
  · intro i j ne
    apply inj
    rw [map_mul,h.orth _ _ ne,map_zero]
  · exact fun i he => h.live i (by rw [he,map_zero])

variable {K L Ω : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
  [Field Ω] [Algebra K Ω]

theorem descend (θ : L →ₐ[K] Ω)
    {m : ℕ} (hm : Fintype.card I ≤ m) (d : m.factorial ∣ Module.finrank K L)
    {A : Matrix (X × X) (X × X) K} {Q : I → Matrix X X Ω}
    (h : Cut Q) (g : (algebraMap K Ω).mapMatrix A = copy Q) :
    ∃ W : I → Matrix X X L, Cut W ∧
      (algebraMap K L).mapMatrix A = copy W ∧ ∀ i, θ.toRingHom.mapMatrix (W i) = Q i := by
  let f := System.frob K Ω
  have e : copy (fun i => f.mapMatrix (Q i)) = copy Q := by
    rw [← copy_map,← g]
    ext x y
    exact (FiniteField.frobeniusAlgHom K Ω).commutes _
  obtain ⟨p,hp⟩ := unique (mapped f h) h e
  obtain ⟨v,hv⟩ := Extension.permuted θ.toRingHom hm d
    (fun i (xy : X × X) => Q i xy.1 xy.2) p
    (fun i xy => congrArg (fun M : Matrix X X Ω => M xy.1 xy.2) (hp i).symm)
  let W : I → Matrix X X L := fun i => Matrix.of fun x y => v i (x,y)
  have r (i) : θ.toRingHom.mapMatrix (W i) = Q i :=
    Matrix.ext fun x y => hv i (x,y)
  refine ⟨W,reflected θ.toRingHom W (by simp only [r];exact h),?_,r⟩
  have z : θ.toRingHom.mapMatrix ((algebraMap K L).mapMatrix A) = (algebraMap K Ω).mapMatrix A :=
    Matrix.ext fun x y => θ.commutes _
  rw [g] at z
  have w : θ.toRingHom.mapMatrix (copy W) = copy Q := by
    rw [copy_map]
    simp only [r]
  exact Matrix.ext fun x y => θ.injective
    (congrArg (fun M : Matrix (X × X) (X × X) Ω => M x y) (z.trans w.symm))

end Holant.Oracle.Chart.Cut
