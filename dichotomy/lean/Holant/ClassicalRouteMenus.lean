import Holant.ClassicalRouteRegisters
import Holant.ClassicalRouteOpenRows

/-! Each physical controlled visit supplies the entire one-step list.
Enumerating its nonzero maps also gives the complex schedule and its
prefix certificates. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Holant.Pauli.Route
open Matrix Channel Cook.Directed ClassicalSum.Cycle Oracle.Transfer Display Transition
open scoped Classical Kronecker

variable {α D X : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle α} {S : Set (Gate G D)} {d b : ℕ}
  {U V : Placement α D (Fin d)} {P Q : Fin b → Op (Fin d)}

namespace OpenRows

variable (A : OpenRows S U V P Q)

def key (i : A.labels) : Option (Key b d ℂ) :=
  if A.maps i = 0 then none else some (A.a i,A.b i,A.maps i)

def keys : List (Key b d ℂ) := Finset.univ.toList.filterMap A.key

omit [DecidableEq D] [Nonempty D] in
theorem mem_keys (z : Key b d ℂ) : z ∈ A.keys ↔ ∃ i,A.key i = some z := by
  simp [keys,List.mem_filterMap]

omit [DecidableEq D] [Nonempty D] in
theorem read_key (i : A.labels) : Route.read (A.key i) = A.maps i := by
  by_cases h : A.maps i = 0 <;> simp [key,h,Route.read]

omit [DecidableEq D] [Nonempty D] in
theorem key_relation {i : A.labels} {z : Key b d ℂ} (h : A.key i = some z) :
    A.relation z.1 z.2.1 z.2.2 := by
  unfold key at h
  split at h
  · contradiction
  next hmap =>
    obtain rfl := (Option.some.inj h).symm
    exact ⟨i,rfl,rfl,rfl,hmap⟩

def menu (take : X → A.labels) : Menu S U V A.keys (A.key ∘ take) where
  I := A.labels
  R := A.space
  P := A.control
  E := A.sectors
  code := A.code
  key := A.key
  exactList := A.mem_keys
  gate := by simpa only [A.read_key] using A.physical
  take := take
  eval _ := rfl

omit [DecidableEq D] [Nonempty D] in
theorem keys_step {z : Key b d ℂ} (h : z ∈ A.keys) : ProductOf (P z.1) (Q z.2.1) z.2.2 := by
  obtain ⟨i,hi⟩ := (A.mem_keys z).mp h
  obtain ⟨j,h₀,h₁,hm,hn⟩ := A.key_relation hi
  simpa only [ProductOf,h₀,h₁,hm] using A.transfer j (hm.symm ▸ hn)

omit [DecidableEq D] [Nonempty D] in
theorem keys_both {z t : Key b d ℂ} (hz : z ∈ A.keys) (ht : t ∈ A.keys) :
    Both S U V z.2.2 t.2.2 := by
  obtain ⟨i,hi⟩ := (A.mem_keys z).mp hz
  obtain ⟨j,hj⟩ := (A.mem_keys t).mp ht
  exact A.comparable (A.key_relation hi) (A.key_relation hj)

end OpenRows

variable {n : ℕ} {site : Fin (n+1) → Placement α D (Fin d)}
  {E : Fin (n+1) → Fin b → Op (Fin d)}
  (start : OpenRows S (site 0) (site 0) (E 0) (E 0))
  (step : ∀ i : Fin n,OpenRows S (site i.castSucc) (site i.succ) (E i.castSucc) (E i.succ))
  (enter : X → start.labels) (advance : ∀ i,X → (step i).labels)

def scheduleOfRows : Schedule X b d ℂ where
  steps := n
  initial := start.keys
  options i := (step i).keys
  enter := start.key ∘ enter
  action i := (step i).key ∘ advance i

def listsOfRows : Lists S (scheduleOfRows start step enter advance) where
  site := site
  E := E
  initial _ := start.keys_step
  entry i _ := (step i).keys_step
  pairInitial _ h _ := start.keys_both h
  pairEntry i _ h _ := (step i).keys_both h

def menusOfRows (orth : ∀ i x y,x ≠ y → E i x * E i y = 0) :
    Menus (listsOfRows start step enter advance) where
  start := start.menu enter
  visit i := (step i).menu (advance i)
  compatible := orth

end Holant.Pauli.Route
