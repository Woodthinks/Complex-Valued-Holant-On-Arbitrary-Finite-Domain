import Holant.ChannelFlagMaskTransport
import Holant.DescentTuple
import Holant.TorusRefined

/-!
# The chart family after simultaneous deletion

The surviving model is gauge equivalent to a member of the original
physical cone. A block-preserving change of coordinates applied before
pricing commutes with deletion and is allowed independently of the
support bases.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Channel.Mixing Channel.Corners Gauge 
open Channel (powerAt)
open Channel.Filtration
open Channel.Filtration.Physical (Input edge)

variable {W : Type} {I : W → Type} {pin : (Σ v, I v) ≃ C × Bool}
  {k : Type} [Field k] {v : Descent.Place k}


variable [Fintype W] [DecidableEq W] [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  [Nonempty D]


omit [DecidableEq W] [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] [Nonempty D] in
theorem of_packed {X : Input v.A D I} (h : Packed.Orbit
    (Physical.pack pin (Descent.complexify v X)) (Packed.ofOperator T))
    (H : Pauli.Physical S) (ht : Has S T) : Family v pin X := by
  obtain ⟨g,hg⟩ := h
  refine ⟨T,subset_closure ⟨g,?_⟩,S,H,ht⟩
  rw [← Packed.ofOperator_tensor,← Packed.ofOperator_act] at hg
  ext x y
  exact congrFun hg (separate (x,y))

namespace Data
open Pauli.Torus
variable {X : Input v.A D I} (d : Data v pin X) (r : d.sites.Toral)

theorem aligned : Aligned d.sites.sides pin :=
  fun t => Local.apply_other pin t.val

def chartInput (c : W → ℂ) : Input ℂ D I :=
  d.sites.pad (fun u => c u • d.sites.read r.Q u)

variable (c : W → ℂ) (hc : ∏ u,c u = d.form.scale)
    {s : (Σ u,r.tuples u) → ℚ} (H : (r.P pin).Selection (r.prices pin) s)
    (hs : Weight.lift s ∈ Weight.Pattern.variations r.values)

theorem mask_names :
    Descent.masked (r.refined pin) H (d.chartInput r c) =
      Descent.masked (r.name pin) H (d.chartInput r c) := by
  funext u t
  by_cases h : d.chartInput r c u t = 0
  · simp [Descent.masked,h]
  obtain ⟨x,rfl,_⟩ := d.sites.pad_ne (fun u => c u • d.sites.read r.Q u) h
  let w := d.sites.codeWord u x
  have he : Physical.kind (r.P pin).pin (r.refined pin) u w =
      Physical.kind (r.P pin).pin (r.name pin) u w := by
    funext i
    let a := Sigma.mk u i
    exact (r.refined_code d.aligned a (x i)).trans (r.name_code d.aligned a (x i)).symm
  unfold Descent.masked
  rw [he]

include hc hs in
theorem face_operator :
    ∃ T : Many.Op C D, Has d.pool T ∧ Packed.Orbit
      (Physical.pack pin (Descent.masked (r.refined pin) H (d.chartInput r c))) (Packed.ofOperator T) := by
  rw [d.mask_names r c H]
  let N := d.sites
  let f := deform (r.gate H) N.ket
  refine ⟨d.form.scale • Local.tensor pin f,
    d.filtered _ (r.available H d.aligned d.valid hs),?_⟩
  apply Packed.Orbit.symm
  obtain ⟨g,hg⟩ := r.mask_read H rfl (fun _ => rfl)
  have he : Descent.masked (r.name pin) H (d.chartInput r c) =
      fun u => c u • Local.act pin g f u := by
    change Descent.masked (r.name pin) H (d.chartInput r c) =
      fun u => c u • Local.act pin g (deform (r.gate H) d.sites.ket) u
    rw [hg]
    funext u t
    rw [Descent.masked,chartInput,← d.sites.code_pad,Matrix.mulVec_smul,Pi.smul_apply,
      Pi.smul_apply,Descent.masked,← d.sites.code_pad]
    split <;> simp
  refine ⟨g,?_⟩
  rw [he,← Packed.ofOperator_tensor,tensor_scaled,Local.tensor_act,hc,
    ← Packed.ofOperator_act,Many.act,Many.act,Matrix.mul_smul,Matrix.smul_mul]

variable {p : ℕ} {g : Input v.A D I}

include hc hs in
theorem project (h : Descent.Model v p (r.P pin) (r.refined pin) s (d.chartInput r c) g)
    (hz : H.level = 0) : Family v pin (Descent.face (r.refined pin) H g) := by
  obtain ⟨T,ht,he⟩ := d.face_operator r c hc H hs
  exact of_packed ((h.face_orbit H hz).trans he) d.valid ht

include hc hs in
theorem project_change (u : Many.Group C D) (hu : Physical.Respects (r.refined pin) u)
    (h : Descent.Model v p (r.P pin) (r.refined pin) s
      (Local.act pin u (d.chartInput r c)) g) (hz : H.level = 0) :
    Family v pin (Descent.face (r.refined pin) H g) := by
  let f := d.chartInput r c
  let a : Input ℂ D I := fun i t => if Descent.keep H i t then 1 else 0
  have he : Physical.Multiple pin (r.refined pin) a f (Descent.masked (r.refined pin) H f) := by
    intro i t
    simp only [a,Descent.masked,ite_mul,one_mul,zero_mul]
    rfl
  have hv : Local.act pin u (Descent.masked (r.refined pin) H f) =
      Descent.masked (r.refined pin) H (Local.act pin u f) := by
    funext i t
    rw [he.act hu]
    simp only [a,Descent.masked,ite_mul,one_mul,zero_mul]
    rfl
  obtain ⟨T,ht,ho⟩ := d.face_operator r c hc H hs
  apply of_packed _ d.valid ht
  refine (h.face_orbit H hz).trans (Packed.Orbit.trans ?_ ho)
  exact Packed.Orbit.symm ⟨u,by rw [← Physical.pack_act,hv]; rfl⟩

end Data
end Holant.Many.Restart
