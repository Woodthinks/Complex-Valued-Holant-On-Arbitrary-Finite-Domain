import Holant.ChannelFlagMassAlgebra

/-!
# Enlarging the allowed spectral list

One may select sectors using the set of actual one-port eigenvalues.
The finite template list only has to be supplied afterwards.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Channel.Filtration.Spectra
open Pauli
open scoped Classical

def Included (L L' : Set ℂ) : Prop := L ⊆ L'

namespace Included
variable {L L' H H' : Set ℂ}

theorem union (h : Included L L') (k : Included H H') : Included (L ∪ H) (L' ∪ H') :=
  Set.union_subset_union h k

theorem zero (h : Included L L') : Included (insert 0 L) (insert 0 L') :=
  Set.insert_subset_insert h

theorem one (h : Included L L') : Included (insert 1 L) (insert 1 L') :=
  Set.insert_subset_insert h

theorem mul (h : Included L L') (k : Included H H') :
    Included (Set.image2 (· * ·) L H) (Set.image2 (· * ·) L' H') := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact ⟨a,h ha,b,k hb,rfl⟩

theorem div (h : Included L L') (k : Included H H') :
    Included (Set.image2 (· / ·) L H) (Set.image2 (· / ·) L' H') := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact ⟨a,h ha,b,k hb,rfl⟩

theorem inv (h : Included L L') :
    Included ((fun x => x⁻¹) '' L) ((fun x => x⁻¹) '' L') := Set.image_mono h

theorem sq (h : Included L L') :
    Included ((fun x : ℂ => x ^ 2) '' L) ((fun x : ℂ => x ^ 2) '' L') := Set.image_mono h

theorem sums (h : Included L L') (n : ℕ) : Included (sums n L) (sums n L') := by
  intro z hz
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hz
  obtain ⟨b,f,rfl⟩ := Set.mem_iUnion.mp ha
  exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b,fun i => ⟨(f i).val,h (f i).property⟩,rfl⟩⟩

theorem ranks (n : ℕ) : Included (ranks n) (ranks n) := Set.Subset.rfl

theorem multipliers (h : Included L L') (n : ℕ) : Included (multipliers n L) (multipliers n L') :=
  (h.zero.sums n).inv

theorem mixtures (h : Included L L') (n : ℕ) : Included (mixtures n L) (mixtures n L') :=
  ((ranks n).mul h.zero).sums n

theorem spectator (h : Included L L') (n : ℕ) : Included (spectator n L) (spectator n L') :=
  (h.sums n).div ((h.sums n).sums n)

theorem grow (h : Included L L') (n : ℕ) : Included (grow n L) (grow n L') :=
  (h.union ((h.sums n).mul (h.spectator n))).union ((h.spectator n).sq.sums n)

theorem tests (h : Included L L') (n : ℕ) : Included (tests n L) (tests n L') := by
  have a := h.mixtures n
  have b := a.multipliers n
  exact b.union ((b.mul (a.union h).zero).grow n)

theorem cross (h : Included L L') (k : Included H H') (n : ℕ) : Included (Mass.cross n L H) (Mass.cross n L' H') :=
  ((h.mul k).mul (h.multipliers n)).zero

theorem chain (h : Included L L') (n m : ℕ) : Included (Mass.chain n L m) (Mass.chain n L' m) := by
  induction m with
  | zero => exact h.zero.sums n
  | succ m ih => exact ih.union (((ranks n).mul ih).cross ((ranks n).mul (h.zero.sums n)) n)

theorem singles (h : Included L L') (n : ℕ) : Included (Mass.singles n L) (Mass.singles n L') :=
  ((h.chain n n).mul (h.multipliers n)).mul h.zero

theorem stages (h : Included L L') (n m : ℕ) : Included (Mass.stages n L m) (Mass.stages n L' m) := by
  induction m with
  | zero => exact h.one
  | succ m ih => exact ih.grow n

theorem unitList (h : Included L L') (n : ℕ) : Included (Mass.unitList n L) (Mass.unitList n L') :=
  (h.multipliers n).mul h.zero

theorem jointList (h : Included L L') (n : ℕ) : Included (Mass.jointList n L) (Mass.jointList n L') :=
  (h.zero.sums n).mul (((h.unitList n).stages n n).zero)

theorem triple (n : ℕ) : Included (Mass.triple n) (Mass.triple n) :=
  ((ranks n).mul (ranks n)).mul (ranks n)

theorem cutList (h : Included L L') (n : ℕ) : Included (Mass.cutList n L) (Mass.cutList n L') :=
  (triple n).mul (h.union (h.jointList n)).zero

theorem tables (h : Included L L') (n : ℕ) : Included (Mass.tables n L) (Mass.tables n L') :=
  ((h.singles n).zero.sums n).cutList n

theorem scan (h : Included L L') (n : ℕ) : Included (Mass.scan n L) (Mass.scan n L') :=
  (h.union (h.singles n)).union ((h.tables n).tests n)

end Included
end Holant.Channel.Filtration.Spectra
