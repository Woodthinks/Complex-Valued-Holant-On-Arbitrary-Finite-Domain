import Holant.ClassicalAlong

/-!
# Tests on an arbitrary active array

The incidence spaces now have independent dimensions and are only
isometrically included in the physical spaces. A logical cut still
exposes its actual matched decomposition and physical sector equality.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Assembly

open Change MatchedSpace

variable {C D I X Y : Type} [Fintype I] [DecidableEq I]
  {B K : I → Type} [∀ i, Fintype (B i)] [∀ i, Fintype (K i)]
  [∀ i, Nonempty (B i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
  [Fintype C] [DecidableEq C] [Fintype D] {base : Cook.Directed.Bundle C}
  {s : Finset I} {j : I} {P : ∀ i, Placement C D (B i)}
  {S : Set (Gate base D)} {U : ∀ i, Matrix (B i) (K i) ℂ} {g : Config K → ℂ}

structure Included (P : ∀ i, Placement C D (B i)) (S : Set (Gate base D))
    (U : ∀ i, Matrix (B i) (K i) ℂ) (g : Config K → ℂ) : Prop where
  iso : ∀ i, (U i)ᴴ * U i = 1
  gate : ∀ i, (P i).Allows S (U i * (U i)ᴴ)
  source : Available P S (kron U *ᵥ g)

omit [∀ i, Nonempty (B i)] [∀ i, Nonempty (K i)] in
theorem Included.scale (h : Included P S U g) (c : ℂ) : Included P S U (c • g) where
  iso := h.iso
  gate := h.gate
  source := by
    rw [Matrix.mulVec_smul]
    exact h.source.scale c

theorem Included.marginal [Fintype X] [Fintype Y] [DecidableEq Y]
    {M : Change.Bundle B s X} {N : Change.Bundle K s Y} {A : Matrix X Y ℂ}
    {Q : Placement C D X}
    (h : Included P S U g) (L : Layout P M Q) (a : Along U M N A) :
    Q.Allows S (Channel.expand A (reduced g N)) := by
  rw [← a.reduce h.iso]
  exact L.marginal h.source

variable [DecidableEq D]

theorem Included.cut [Fintype Y]
    (h : Included P S U g) (H : Physical S) (hn : NormOne g)
    (M : Change.Bundle K s Y) (hj : j ∉ s) :
    ∃ N : Blocks (K j) Y, N.rho = reduced g (M.add j hj) ∧
      ((P j).pair (P j)).Allows S
        (Channel.expand (U j ⊗ₖ U j) (Register.control (block N) (block N))) := by
  classical
  obtain ⟨A,ha⟩ := Along.ordered U h.iso M
  let L : Layout P ((Change.Bundle.view B s).add j hj) ((P j).pair (space P s)) :=
    (single P j).pair (view P s) (by simpa using hj) (by simp)
  have q : Along U ((Change.Bundle.view B s).add j hj) (M.add j hj) (U j ⊗ₖ A) :=
    (Along.single U h.iso j).pair ha (by simpa using hj) (by simp)
  exact Inside.controlled_corner H (h.iso j) ha.iso (reduced_psd g _)
    (reduced_trace g _ hn) (h.marginal L q)

structure Step (P : ∀ i, Placement C D (B i)) (S : Set (Gate base D))
    (U : ∀ i, Matrix (B i) (K i) ℂ) (g : Config K → ℂ) where
  j : I
  s : Finset I
  outside : j ∉ s
  Y : Type
  [finite : Fintype Y]
  rest : Change.Bundle K s Y
  N : Blocks (K j) Y
  source : N.rho = reduced g (rest.add j outside)
  register : ((P j).pair (P j)).Allows S
    (Channel.expand (U j ⊗ₖ U j) (Register.control (block N) (block N)))
  full : (left N.rho).PosDef
  proper : Proper N

attribute [instance] Step.finite

theorem Included.step (h : Included P S U g) (H : Physical S) (hn : NormOne g)
    (hp : ∀ j, (reduced g (Change.Bundle.one K j)).PosDef) :
    Nonempty (Step P S U g) ∨ Ready g := by
  classical
  refine or_iff_not_imp_left.mpr fun hh => ⟨hn,hp,?_⟩
  intro j s hj Y hY M
  obtain ⟨N,he,hg⟩ := h.cut H hn M hj
  have hl : (left N.rho).PosDef := by rw [he,first]; exact hp j
  have ht : ¬ Proper N := fun hh' => hh ⟨⟨j,s,hj,Y,M,N,he,hg,hl,hh'⟩⟩
  have hs : Subsingleton (Fin N.n) := not_nontrivial_iff_subsingleton.mp
    (fun ht' => ht (Or.inl ht'))
  obtain ⟨i⟩ := amplitude_nonempty N.p
  refine ⟨N,he,hs,i,?_⟩
  rcases subsingleton_or_nontrivial (N.A i) with ha|ha
  · exact Or.inl ha
  exact Or.inr (not_nontrivial_iff_subsingleton.mp (fun hh' => ht (.inr ⟨i,ha,hh'⟩)))

end Assembly

namespace Sites

open Change Assembly

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)

def maps (v : V) (i : I v) : Matrix (B ⟨v,i⟩) (N.Kept ⟨v,i⟩) ℂ :=
  N.inclusion ⟨v,i⟩

theorem included (v : V) : Included (N.P v) S (N.maps v) (N.activeKet v) where
  iso i := (N.oriented ⟨v,i⟩).iso
  gate i := (N.oriented ⟨v,i⟩).gate
  source := by
    change Available (N.P v) S (N.localMap v *ᵥ N.activeKet v)
    rw [N.local_restore]
    exact N.available v

theorem normalized (v : V) :
    ∃ c : ℂ, c ≠ 0 ∧ NormOne (c • N.activeKet v) ∧
      Included (N.P v) S (N.maps v) (c • N.activeKet v) ∧
      ∀ i : I v, (reduced (c • N.activeKet v) (Change.Bundle.one (Local I N.Kept v) i)).PosDef := by
  obtain ⟨c,hc,hn⟩ := Assembly.normalize (N.active_live v)
  refine ⟨c,hc,hn,(N.included v).scale c,fun i => ?_⟩
  apply faithful (reduced_psd _ _)
  rw [reduced_scale,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hc (star_ne_zero.mpr hc)))]
  exact Matrix.rank_of_isUnit _ (N.full ⟨v,i⟩).isUnit

theorem active_step [DecidableEq D] (H : Physical S) (v : V) :
    ∃ c : ℂ, c ≠ 0 ∧
      (Nonempty (Step (N.P v) S (N.maps v) (c • N.activeKet v)) ∨ Ready (c • N.activeKet v)) := by
  obtain ⟨c,hc,hn,hh,hp⟩ := N.normalized v
  exact ⟨c,hc,hh.step H hn hp⟩

end Sites

end Holant.Pauli

