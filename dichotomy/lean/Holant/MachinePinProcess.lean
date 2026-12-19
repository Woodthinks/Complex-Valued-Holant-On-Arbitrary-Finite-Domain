import Holant.MachineAudit
import Holant.MachinePrepared

/-!
# Updating a layered history

A pin adds a single list of explicitly stored trials to the bank.
The seed and the first layer expose precisely the operations
required for the next pin.
-/

set_option autoImplicit false
namespace Holant.Oracle.Traceback
open Transitions ClassicalSum ClassicalSum.Learning

variable {ι : Type} {D : ι → Type}
variable [Fintype ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable (o : OrderOf ι) (test : Row D → Bool) (c : Proposals D)
variable (u : Row D) (r : ℕ) (l i : ι) (s : D l) (a : D i)

def pick : Except (Row D) (Option (Trail D)) :=
  (explore o u r (pairColor l i) test c (Fintype.card ι)).bind fun xs =>
    .ok (xs.find? (fun f => decide (pairColor l i (act f.table u) = (s,a))))

theorem pick_exact :
    (pick o test c u r l i s a).map (Option.map (reveal test c.devices)) =
      Learning.locate o test c u r l i s a := by
  unfold pick Learning.locate
  rw [← explore_exact]
  cases explore o u r (pairColor l i) test c (Fintype.card ι) with
  | error _ => rfl
  | ok ts =>
    simp only [Except.map,Except.bind,List.find?_map]
    rfl

def trial (k : Key D) : Except (Row D) (Option (Trail D)) :=
  match c.seed with
  | none => .ok none
  | some x =>
    (pick o test c x 0 l k.1 s k.2.1).bind fun q =>
      match q with
      | none => .ok none
      | some g => pick o test c (act g.table x) (o k.1).val l k.1 s k.2.2

theorem trial_exact (k : Key D) :
    (trial o test c l s k).map (Option.map (reveal test c.devices)) =
      Learning.candidate o test c l s k := by
  unfold trial Learning.candidate
  cases c.seed with
  | none => rfl
  | some x =>
    dsimp only
    rw [← pick_exact]
    cases pick o test c x 0 l k.1 s k.2.1 with
    | error _ => rfl
    | ok q =>
      cases q with
      | none => rfl
      | some g => exact pick_exact _ _ _ _ _ _ _ _ _

def initialRow : Except (Row D) (Option (Row D)) :=
  match c.seed with
  | none => .ok none
  | some x => (pick o test c x 0 l l s s).bind fun q => .ok (q.map fun g => act g.table x)

theorem initialRow_exact : initialRow o test c l s = nextSeed o test c l s := by
  unfold initialRow nextSeed
  cases c.seed with
  | none => rfl
  | some x =>
    dsimp only
    rw [← pick_exact]
    cases pick o test c x 0 l l s s with
    | error _ => rfl
    | ok q => cases q <;> rfl

abbrev State (D : ι → Type) := Option (Row D) × Bank D

def boot (a : Certificate D) : State D := (a.seed,[([],a.maps.map start)])

variable (p : Pins D) (ks : List (Key D))

def snapshot (u : State D) : Proposals D := ⟨u.1,devices test p u.2⟩

omit [Fintype ι] [∀ i, Fintype (D i)] in
theorem snapshot_boot (b : Certificate D) : snapshot test p (boot b) = basic b := by
  simp only [snapshot,boot,basic,devices,List.map_map]
  rfl

def pin (u : State D) (is : List ι) (l : ι) (a : D l) : Except (Row D) (State D) :=
  let t := pinCheck test p is
  let b := snapshot test p u
  (initialRow o t b l a).bind fun q =>
    (batch (trial o t b l a) ks).bind fun gs =>
      .ok (q,(is,gs.filterMap id)::u.2)

theorem pin_exact (v : State D) (is : List ι) :
    (pin o test p ks v is l s).map (snapshot test p) =
      pinStep o (pinCheck test p is) (snapshot test p v) ks l s := by
  let t := pinCheck test p is
  let b := snapshot test p v
  dsimp only [pin,pinStep]
  rw [← initialRow_exact,← batch_result _ _ _ (trial_exact o t b l s)]
  cases initialRow o t b l s with
  | error _ => rfl
  | ok q =>
    cases batch (trial o t b l s) ks with
    | error _ => rfl
    | ok gs =>
      change Except.ok (snapshot test p (q,(is,gs.filterMap id)::v.2)) =
        (Except.ok ⟨q,(gs.map (Option.map (reveal t b.devices))).filterMap id⟩ :
          Except (Row D) (Proposals D))
      simp only [snapshot,devices,filter_result]
      rfl

def process (b : Certificate D) : List ι → Except (Row D) (State D)
  | [] => .ok (boot b)
  | i :: is =>
    (process b is).bind fun v =>
      match p i with
      | none => .ok v
      | some a => pin o test p ks v is i a

theorem process_exact (b : Certificate D) (is : List ι) :
    (process o test p ks b is).map (snapshot test p) =
      pinAll o test (basic b) ks p is := by
  induction is with
  | nil => exact congrArg Except.ok (snapshot_boot test p b)
  | cons j is ih =>
    rw [process,pinAll,← ih]
    cases process o test p ks b is with
    | error _ => rfl
    | ok v =>
      cases p j with
      | none => rfl
      | some a => exact pin_exact o test j a p ks v is

theorem query_exact (b : Certificate D) (is : List ι) :
    (process o test p ks b is).map Prod.fst =
      query o test (basic b) ks is p := by
  unfold query
  rw [← process_exact]
  cases process o test p ks b is <;> rfl

end Holant.Oracle.Traceback
