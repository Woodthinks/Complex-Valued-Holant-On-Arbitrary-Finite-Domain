import Holant.MachineCutMany
import Holant.MachineSectorTupleRead
import Holant.ListBook

/-! A readable physical copy tensor yields a dense readable list of its
actual lines in a bounded finite extension. Cut uniqueness preserves
the physical packet up to the unavoidable ordering of its labels. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Oracle.Chart.Cut
open Matrix Oracle.Book
open scoped Classical

variable {X H : Type} [Fintype H] [DecidableEq H]
  {enc : X → Word} {K L Ω : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (L x)] [∀ x,Fintype (L x)] [∀ x,Algebra (K x) (L x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)] {e : Index K} {f : Index L} {m : ℕ}

/-- The dense line numbers are read by filtering the bounded search
slots; they are in bijection with the actual physical lines. -/
def denseLabels (P : ∀ x,Fin m → Matrix H H (L x)) (x : X) : List (Fin m) :=
  (List.finRange m).filter (fun i => decide (P x i ≠ 0))

def denseSelect (P : ∀ x,Fin m → Matrix H H (L x)) (x : X)
    (i : Fin (denseLabels P x).length) : Fin m := (denseLabels P x).get i

omit [DecidableEq H] [∀ x,Fintype (L x)] in
theorem denseSelect_live (P : ∀ x,Fin m → Matrix H H (L x)) (x : X)
    (i : Fin (denseLabels P x).length) : P x (denseSelect P x i) ≠ 0 := by
  have h := List.get_mem (denseLabels P x) i
  simpa [denseLabels,denseSelect] using h

def denseUsedEquiv (P : ∀ x,Fin m → Matrix H H (L x)) (x : X) :
    Fin (denseLabels P x).length ≃ Used (P x) := by
  apply Equiv.ofBijective (fun i => ⟨denseSelect P x i,denseSelect_live P x i⟩)
  constructor
  · intro i j eq
    apply (List.nodup_iff_injective_get.mp ((List.nodup_finRange m).filter _))
    exact congrArg Subtype.val eq
  · intro i
    have member : i.val ∈ denseLabels P x := by simp [denseLabels,i.property]
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp member
    exact ⟨j,Subtype.ext hj⟩

omit [DecidableEq H] [∀ x,Fintype (L x)] in
theorem denseLabels_read (ops : f.RingOps false (fun _ => True) enc)
    (P : ∀ x,Fin m → Matrix H H (L x)) (read : ∀ j,MatRead enc f (fun x => P x j)) :
    Tape enc (fun _ => Tape.array (Tape.number (n := m))) (denseLabels P) := by
  apply (Tape.range (.const _ m)).filter
  intro Y code r j hr hj
  have g := ops.read r hr
  have test (i : Fin m) : Tests code (fun y => j y = i) :=
    (hj.finite.eq (.const _ i.val)).iff (fun _ => Fin.ext_iff.symm)
  have all : Tests code (fun y => ∀ i,j y = i → P (r y) i ≠ 0) :=
    Known.all fun i => (test i).imp ((((read i).read r hr).eq (MatRead.zero g H H)).not)
  exact (all.iff (fun y => ⟨fun h => h _ rfl,fun h i eq => eq ▸ h⟩)).map
    (fun p : Prop => decide p) |>.cong (fun y => by simp)

/-- `M` may be any computed representation of the common physical
copy tensor; the searched finite-field lines then name exactly the
actual Ω packet. -/
theorem recover_dense_copy (extension : Extension.Indexed enc e f)
    (θ : ∀ x,L x →ₐ[K x] Ω x)
    {J : X → Type} [∀ x,Fintype (J x)]
    (size : ∀ x,Fintype.card (J x) ≤ m)
    (degree : ∀ x,m.factorial ∣ Module.finrank (K x) (L x))
    {M : ∀ x,Matrix (H × H) (H × H) (K x)} (readM : MatRead enc e M)
    {Q : ∀ x,J x → Matrix H H (Ω x)} (cut : ∀ x,Cut (Q x))
    (copy : ∀ x,(algebraMap (K x) (Ω x)).mapMatrix (M x) = Cut.copy (Q x)) :
    ∃ P : ∀ x,Fin m → Matrix H H (L x),
      (∀ i,MatRead enc f (fun x => P x i)) ∧
      Tape enc (fun _ => Tape.array (Tape.number (n := m))) (denseLabels P) ∧
      ∀ x,∃ names : Fin (denseLabels P x).length ≃ J x,
        ∀ i,(θ x).toRingHom.mapMatrix (P x (denseSelect P x i)) = Q x (names i) := by
  obtain ⟨P,read,matched⟩ := Cut.many extension θ size degree readM cut copy
  refine ⟨P,read,denseLabels_read extension.field P read,?_⟩
  intro x
  obtain ⟨_,names,eq⟩ := matched x
  exact ⟨(denseUsedEquiv P x).trans names,fun i => eq ((denseUsedEquiv P x) i)⟩

end Holant.Oracle.Chart.Cut
