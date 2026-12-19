import Holant.MachineRelaySites

/-!
# Bidirectional matrix-label transport along a physical edge
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Slot Change Assembly Oracle.Chart
open scoped Kronecker Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v} {t : N.Sources}

namespace Profile

abbrev Fiber (A : N.Profile p) (a : A.Point) := A.L.T a.1 a.2

def wire (t : N.Sources) {A : N.Profile t.val} {L : N.Profile (N.σ t.val)}
    (e : L = A.reverse (t := t)) (a : A.Point) : Matrix (A.Fiber a) (L.Fiber (flip t e a)) ℂ := by
  subst L
  exact (1 : Op (A.Fiber a))

def family {A : N.Profile p} (F : A.Packets) (a : A.Point) (P : Op (A.Fiber a × A.Fiber a)) :=
  ∃ (hx : A.Marked a.1 a.2) (j : Fin (F a.1 a.2 hx).n), P = (F a.1 a.2 hx).T.lineProjector j

theorem wire_lines {A : N.Profile t.val} {L : N.Profile (N.σ t.val)}
    (e : L = A.reverse (t := t)) (a : A.Point) (F : A.Packets) (K : L.Packets)
    (h : HEq K (A.reflect (t := t) F)) :
    let W := wire t e a
    W * Wᵀ = 1 ∧ Wᵀ * W = 1 ∧
    (∀ P, family K (flip t e a) P ↔ ∃ M, family F a M ∧ P = Relay.pass W Wᵀ M) ∧
    (∀ P, family F a P ↔ ∃ M, family K (flip t e a) M ∧ P = Relay.pass Wᵀ W M) := by
  subst L
  have hh := eq_of_heq h
  subst K
  let r (hx : A.Marked a.1 a.2) := F a.1 a.2 hx
  have g (hx : A.Marked a.1 a.2) (j : Fin (r hx).n) :
      (r hx).T.transposed.lineProjector j =
      Relay.pass 1 (1 : Op (A.Fiber a)) ((r hx).T.lineProjector j) := by
    let _ := (r hx).group
    have ht := (r hx).T.partner_projection (1 : Op (A.Fiber a))
      (by simp) (by simp) j
    refine ht.trans ?_
    rw [Matrix.conjTranspose_one]
  have g' (hx : A.Marked a.1 a.2) (j : Fin (r hx).n) :
      (r hx).T.lineProjector j =
      Relay.pass 1 (1 : Op (A.Fiber a)) ((r hx).T.transposed.lineProjector j) := by
    let _ := (r hx).group
    have l : (r hx).T.transposed.transposed.lineProjector j = (r hx).T.lineProjector j := by
      simp only [Projective.lineProjector,Projective.transposed_U,Matrix.transpose_transpose]
    rw [← l]
    have ht := (r hx).T.transposed.partner_projection (1 : Op (A.Fiber a))
      (by simp) (by simp) j
    refine ht.trans ?_
    rw [Matrix.conjTranspose_one]
  have t1 : (1 : Op (A.Fiber a)) * (1 : Op (A.Fiber a))ᵀ = 1 := by simp
  have t2 : (1 : Op (A.Fiber a))ᵀ * (1 : Op (A.Fiber a)) = 1 := by simp
  let W : Op (A.Fiber a) := 1
  have revert1 (M : Op (A.Fiber a × A.Fiber a)) : Relay.pass W Wᵀ M = Relay.pass 1 1 M := by
    simp [W]
  have revert2 (M : Op (A.Fiber a × A.Fiber a)) : Relay.pass Wᵀ W M = Relay.pass 1 1 M := by
    simp [W]
  refine ⟨t1,t2,?_,?_⟩
  · intro P
    constructor
    · rintro ⟨hx,j,rfl⟩
      have ha := (A.mirror_mark (t := t) a.1 a.2).mp hx
      exact ⟨_,⟨ha,j,rfl⟩,(g ha j).trans (revert1 _).symm⟩
    rintro ⟨_,⟨hx,j,rfl⟩,rfl⟩
    exact ⟨(A.mirror_mark (t := t) a.1 a.2).mpr hx,j,(revert1 _).trans (g hx j).symm⟩
  intro P
  constructor
  · rintro ⟨hx,j,rfl⟩
    exact ⟨_,⟨(A.mirror_mark (t := t) a.1 a.2).mpr hx,j,rfl⟩,(g' hx j).trans (revert2 _).symm⟩
  rintro ⟨_,⟨hx,j,rfl⟩,rfl⟩
  have ha := (A.mirror_mark (t := t) a.1 a.2).mp hx
  exact ⟨ha,j,(revert2 _).trans (g' ha j).symm⟩

end Profile
end Holant.Pauli.Sites
