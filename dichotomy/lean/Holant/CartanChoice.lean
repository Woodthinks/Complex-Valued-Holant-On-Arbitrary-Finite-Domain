import Holant.CartanAssembly

/-! Maximality holds in the whole Hermitian tangent space since the
marginal logarithm belongs to the chosen subspace. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle Holant.Cartan
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}

structure Choice (R : ∀ i, Set (Op (K i))) (g : Config K → ℂ) where
  site : Spot R g
  T : ∀ i, Submodule ℝ (Space R g i)
  max : ∀ i, (site.bracket i).centralizer (T i) = T i
  push : ∀ i j, ∀ x ∈ T j, site.pushTo i j x ∈ T i

namespace Choice
variable (L : Choice R g)

def torus (i : I) := (L.T i).map (Space R g i).subtype

theorem member (i : I) (x : Space R g i) : x.val ∈ L.torus i ↔ x ∈ L.T i := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact (show y = x from Subtype.ext he) ▸ hy
  exact fun hx => ⟨x,hx,rfl⟩

theorem within (i : I) {M : Op (K i)} (hm : M ∈ L.torus i) : M ∈ Space R g i := by
  obtain ⟨x,_,rfl⟩ := hm
  exact x.property

theorem commute (i : I) {M N : Op (K i)} (hm : M ∈ L.torus i) (hn : N ∈ L.torus i) :
    Commute M N := by
  obtain ⟨x,hx,rfl⟩ := hm
  obtain ⟨y,hy,rfl⟩ := hn
  have hc : x ∈ (L.site.bracket i).centralizer (L.T i) := by rw [L.max]; exact hx
  exact br_zero.mp (congrArg Subtype.val (hc _ hy))

theorem central (i : I) {M : Op (K i)} (hm : M ∈ Space R g i)
    (hc : ∀ N ∈ L.torus i, Commute M N) : M ∈ L.torus i := by
  apply (L.member i ⟨M,hm⟩).mpr
  rw [← L.max i]
  intro y hy
  exact Subtype.ext (br_zero.mpr (hc _ ((L.member _ y).mpr hy)))

theorem identity (i : I) : (1 : Op (K i)) ∈ L.torus i :=
  L.central i ⟨tangent_one (L.site.one_mem i) (L.site.mul i),Matrix.isHermitian_one,
    Commute.one_left _⟩ (fun _ _ => Commute.one_left _)

theorem logarithm (i : I) : supportedLog (reduced g (one K i)) ∈ L.torus i := by
  have hp := L.site.full i
  apply L.central i
  · exact ⟨log_tangent_of_pos hp (L.site.one_mem i) (L.site.mul i) (L.site.log i),
      log_hermitian hp.isHermitian,log_commute hp.posSemidef (Commute.refl _)⟩
  exact fun N hn => log_commute hp.posSemidef (L.within i hn).2.2.symm

theorem maximal (i : I) {M : Op (K i)} (ht : M ∈ Mixing.tangent (R i)) (hm : M.IsHermitian)
    (hc : ∀ N ∈ L.torus i, Commute M N) : M ∈ L.torus i := by
  refine L.central i ⟨ht,hm,?_⟩ hc
  have he := hc _ (L.logarithm i)
  have hp := L.site.full i
  rw [log_real hp.isHermitian] at he
  have h : Mixing.realRotate hp.isHermitian.eigenvectorUnitary hp.isHermitian.eigenvalues =
      reduced g (one K i) := hp.isHermitian.spectral_theorem.symm
  rw [← h]
  refine commutes_of_refinement ?_ he
  intro j k hjk
  simpa only [Function.comp_apply, Real.exp_log (hp.eigenvalues_pos _)] using congrArg Real.exp hjk

end Choice
end Holant.Pauli.Change
