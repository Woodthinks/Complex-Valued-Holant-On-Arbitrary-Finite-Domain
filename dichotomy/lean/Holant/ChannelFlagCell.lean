import Holant.ChannelFlagFiber
import Holant.ChannelFlagLoss
import Holant.ManyLocal

/-!
# The local flag LP for an actual network

A chart is a basis on each incident block. A reversal uses the
inverse transpose, including at the second end of a loop. The full
local action restricts to the support tests on each tuple of blocks.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


abbrev Family (K : Type) (p : C → D → D) (a : C × D) := Space K (p a.1) a.2
abbrev Input (K D : Type) {W : Type} (I : W → Type) := ∀ v, (I v → D) → K

def edge (v : W) (i : I v) := (pin ⟨v,i⟩).1
def dual (v : W) (i : I v) := (pin ⟨v,i⟩).2
def home (v : W) (j : I v × D) := (edge pin v j.1,j.2)
def kind (v : W) (r : I v → D) (i : I v) := p (edge pin v i) (r i)

abbrev Cell (K : Type) [Field K] (pin : (Σ v, I v) ≃ C × Bool)
    (p : C → D → D) (v : W) (t : I v → D) :=
  ∀ i : I v, Slot K (p (edge pin v i)) (t i)

variable (K) in
def word (v : W) (t : I v → D) (r : Cell K pin p v t) : I v → D :=
  fun i => coord K (p (edge pin v i)) (t i) (r i)

section
omit [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]

variable (K) in
theorem word_inj (v : W) (t : I v → D) : Function.Injective (word K pin p v t) :=
  fun _ _ h => funext fun i => Fiber.inj K _ _ (congrFun h i)

variable (K) in
theorem word_iff (v : W) (t r : I v → D) :
    r ∈ Set.range (word K pin p v t) ↔ ∀ i, kind pin p v r i = t i := by
  constructor
  · rintro ⟨z,rfl⟩ i
    exact label K _ _ _
  · intro h
    have e (i : I v) : ∃ j, coord K (p (edge pin v i)) (t i) j = r i := by
      rw [← h i]
      exact cover K _ _
    choose z hz using e
    exact ⟨z,funext hz⟩

variable (K) in
theorem word_surjective (v : W) (r : I v → D) :
    ∃ t s, word K pin p v t s = r :=
  ⟨kind pin p v r,(word_iff _ _ _ v _ r).mpr fun _ => rfl⟩

end

variable (f : Input K D I)

def patch (v : W) : Patch K (Family K p) where
  Occ := I v × D
  Pos := I v
  Label := I v → D
  edge := home pin v
  pick t i := (i,t i)
  dual := dual pin v
  basis j := standard K (p (edge pin v j.1)) j.2
  entry t r := f v (word K pin p v t r)

variable (b : Frames K (Family K p))

def gauge (c : C) := Fiber.unit (p c) (fun a => b (c,a))

def localFrame (v : W) : (patch pin p f v).Chart := fun j => b (home pin v j)

theorem available (g : C → (Matrix D D K)ˣ) (h : ∀ c, Preserves (p c) (g c)) :
    ∃ b, gauge p b = g := by
  choose z hz using fun c => (preserves_iff _ _).mp (h c)
  exact ⟨fun a => z a.1 a.2, funext hz⟩

theorem transform (v : W) (t : I v → D) (r : Cell K pin p v t) :
    Table.transform ((patch pin p f v).pick t) (dual pin v) (patch pin p f v).basis
      (localFrame pin p f b v) ((patch pin p f v).entry t) r =
        Many.Local.act pin (gauge p b) f v (word K pin p v t r) := by
  unfold Table.transform Many.Local.act
  refine Fintype.sum_of_injective _ (word_inj K pin p v t) _ _ ?_ ?_
  · intro z hz
    obtain ⟨i,hi⟩ := not_forall.mp (mt (word_iff K pin p v t z).mpr hz)
    apply mul_eq_zero_of_left
    apply prod_eq_zero (mem_univ i)
    apply not_ne_iff.mp
    intro h
    have e := unit_stays (p (edge pin v i)) (fun a => b (edge pin v i,a))
      (dual pin v i) (word K pin p v t r i) (z i) h
    exact hi (e.symm.trans (label K _ _ _))
  · intro z
    apply congrArg₂ (· * ·) _ rfl
    exact prod_congr rfl fun i _ =>
      (unit_coord (p (edge pin v i)) (fun a => b (edge pin v i,a))
        (dual pin v i) (t i) (r i) (z i)).symm

theorem enabled (v : W) (t : I v → D) (r : Cell K pin p v t) :
    (patch pin p f v).Enabled (localFrame pin p f b v) t r ↔
      Many.Local.act pin (gauge p b) f v (word K pin p v t r) ≠ 0 := by
  exact not_congr (congrArg (· = 0) (transform pin p f b v t r)).to_iff


end Physical

end Holant.Channel.Filtration