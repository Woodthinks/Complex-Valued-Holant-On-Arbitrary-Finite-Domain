import Holant.ChannelFlagBlocks

/-!
# Finite arithmetic recovery of a barycenter

Each sample has its own ordered basis. To test a new basis, permute
the sample weights using the triangular alignment tests, then average.
The block mean formula supplies a complete finite list of candidates
for the global minimum. Their scores need only rational arithmetic
on rational input.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Law

variable [Fintype I] [Finite V] [FiniteDimensional K V] {n : ℕ}
  (p : Law I) (a : I → Flag K V)

section Profile
variable (c : I → Basis (Fin n) K V)

def profile (e : I → Equiv.Perm (Fin n)) (j : Fin n) :=
  p.avg (fun i => (a i).ht (c i (e i j)))

omit [Finite V] [FiniteDimensional K V] in
theorem profile_box (e : I → Equiv.Perm (Fin n)) : Box (p.profile a c e) :=
  fun j => ⟨(p.const (-1)).symm.trans_le
    (p.mono fun i => (coordinate_box (a i) (c i) (e i j)).1),
    (p.mono fun i => (coordinate_box (a i) (c i) (e i j)).2).trans_eq (p.const 1)⟩

def baseScore := p.avg (fun i => pairing (a i) (a i))

variable {e : I → Equiv.Perm (Fin n)} {b : Basis (Fin n) K V}
  (ha : ∀ i, 0 < p.mass i → Sorted (a i) (c i))

include ha in
theorem profile_loss (he : ∀ i, Aligned b (c i) (e i)) {z : Flag K V} (hz : Sorted z b) :
    p.error a z = loss (p.profile a c e) (fun j => z.ht (b j)) + p.baseScore a := by
  have h : p.avg (fun i => pairing z (a i)) =
      ∑ j, z.ht (b j) * p.profile a c e j := by
    refine (p.congr (g := fun i => ∑ j, z.ht (b j) * (a i).ht (c i (e i j)))
      (fun i hi => (he i).pair hz (ha i hi))).trans ?_
    simp only [p.sum,p.scale,profile]
  simp only [error,squared,p.sub,p.scale,p.add,p.const,h,pairing_eq hz.1 hz.1,loss,
    sum_sub_distrib,← mul_sum,baseScore]
  ring

include ha in
theorem center_block (he : ∀ i, Aligned b (c i) (e i)) (hc : Sorted (p.center a) b) (j : Fin n) :
    (p.center a).ht (b j) =
      mean (p.profile a c e) (groupAt (fun i => (p.center a).ht (b i)) j) := by
  refine fit_block (coordinate_box (p.center a) b) (p.profile_box a c e) hc.2 ?_ j
  intro w hw hm
  have h := p.least a (frame b w hw)
  rw [p.profile_loss a c ha he hc,p.profile_loss a c ha he (sorted_frame b hw hm)] at h
  simp only [frame_at,add_le_add_iff_right] at h
  exact h

end Profile

abbrev Axis (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Basis (Index K V) K V

def trial (p : Law I) (a : I → Flag K V) (c : I → Axis K V)
    (e : I → Equiv.Perm (Index K V)) (s : Index K V → Finset (Index K V)) (j : Index K V) :=
  mean (p.profile a c e) (s j)

variable {c : I → Axis K V}

theorem candidate (hs : ∀ i, 0 < p.mass i → Sorted (a i) (c i)) :
    ∃ (b : Axis K V) (s : Index K V → Finset (Index K V)),
      Sorted (p.center a) b ∧ ∀ (e : I → Equiv.Perm (Index K V)), (∀ i, Aligned b (c i) (e i)) →
        ∀ j, (p.center a).ht (b j) = p.trial a c e s j := by
  obtain ⟨d,hd⟩ := sorted_exists (p.center a)
  exact ⟨d,groupAt (fun i => (p.center a).ht (d i)),hd,fun _ he => p.center_block a c hs he hd⟩

theorem winner (hs : ∀ i, 0 < p.mass i → Sorted (a i) (c i))
    (e : Axis K V → I → Equiv.Perm (Index K V))
    (he : ∀ b i, Aligned b (c i) (e b i))
    {z : Flag K V} {b : Axis K V} (hz : Sorted z b)
    (hl : ∀ (d : Axis K V) (s : Index K V → Finset (Index K V)),
      let v := p.trial a c (e d) s
      Box v → Monotone v →
      loss (p.profile a c (e b)) (fun i => z.ht (b i)) ≤ loss (p.profile a c (e d)) v) :
    z = p.center a := by
  obtain ⟨d,s,hd,h⟩ := p.candidate a hs
  have ht : p.trial a c (e d) s = (fun j => (p.center a).ht (d j)) :=
    (funext (h _ (he d))).symm
  have h₀ := hl d s
  dsimp only at h₀
  rw [ht] at h₀
  have h₁ : p.error a z ≤ p.error a (p.center a) := by
    rw [p.profile_loss a c hs (he b) hz,p.profile_loss a c hs (he d) hd]
    exact add_le_add_left (h₀ (coordinate_box _ _) hd.2) _
  exact (squared_zero.mp (le_antisymm (by linarith [p.variance a z])
    (squared_nonneg (p.center a) z))).symm

end Law

end Holant.Channel.Filtration
