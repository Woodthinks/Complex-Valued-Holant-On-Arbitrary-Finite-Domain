import Framework.BlankEdges

/-! A nonzero summand determines the data or blank status of every edge. Conversely any assignment to an erased layout has a unique extension using the blank state. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans
open OddLift Structure

variable {I V E D : Type} {r t : I → ℕ} {l : V → I}
variable (p : Layout (r+t) l E) (f : (i : I) → Tensor D (r i))

def weights (t : I → ℕ) (i : I) : Tensor (Option D) ((r+t) i) := padded (t i) (f i)

def flags (y : E → Option D) (j : E) := (y j).isSome

theorem color [Fintype V] {y : E → Option D}
    (h : (wiring p).term (weights f t) y Empty.elim≠0) : Compatible p (flags y) := by
  have k (v) := (Finset.prod_ne_zero_iff.mp h) v (Finset.mem_univ _)
  constructor
  · rintro ⟨v,j⟩
    obtain ⟨x,m⟩ := supported (t (l v)) (f (l v)) (k v)
    have e := (congrFun m (finSumFinEquiv (.inl j))).symm.trans (marked _ x j)
    change (y (p (separate r t l (.inl ⟨v,j⟩))).1).isSome=true
    have t : y (p (separate r t l (.inl ⟨v,j⟩))).1=some (x j) := e
    rw [t];rfl
  rintro ⟨v,j⟩
  obtain ⟨x,m⟩ := supported (t (l v)) (f (l v)) (k v)
  have e := (congrFun m (finSumFinEquiv (.inr j))).symm.trans (spare _ x j)
  have z : y (vacant p ⟨v,j⟩).1=none := e
  rw [flags,z];rfl

variable {p} {a : E → Bool}

theorem forced (c : Compatible p a) {b : E → Bool} (d : Compatible p b) : a=b := by
  funext u
  rcases covers p (u,false) with ⟨j,w⟩|⟨j,w⟩
  · have k := (c.data j).trans (d.data j).symm
    rwa [w] at k
  have k := (c.blank j).trans (d.blank j).symm
  rwa [w] at k

def extendState (a : E → Bool) (z : Used a → D) (u : E) : Option D :=
  if h : a u then some (z ⟨u,h⟩) else none

theorem injection : Function.Injective (extendState a (D := D)) := by
  intro x y h
  funext u
  have t := congrFun h u.val
  simpa [extendState,u.property] using t

theorem image (y : E → Option D) (h : flags y=a) :
    y ∈ Set.range (extendState a) := by
  have k (u : Used a) : ∃ j, y u.val=some j := by
    have t : (y u.val).isSome=true := (congrFun h u.val).trans u.property
    cases w : y u.val with
    | none => rw [w] at t; contradiction
    | some j => exact ⟨j,rfl⟩
  choose z hz using k
  refine ⟨z,funext fun u => ?_⟩
  unfold extendState
  split
  next t => exact (hz ⟨u,t⟩).symm
  next t =>
    rw [← h,flags] at t
    cases w : y u with
    | none => rfl
    | some j => rw [w] at t; contradiction

end Holant.Framework.Plans
