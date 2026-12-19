import Holant.ClassicalTraining

/-!
# Explicit training data

An unevaluated failure locator for a newly trained device is the
identity. Thus a certificate stores precisely the initial row and
the list of successful tables.
-/

set_option autoImplicit false
namespace Holant.Oracle.Traceback
open Transitions ClassicalSum ClassicalSum.Learning

theorem batch_result {A B C E : Type} (f : A → Except E B) (g : A → Except E C)
    (h : B → C) (he : ∀ x, (f x).map h = g x) (xs : List A) :
    (batch f xs).map (List.map h) = batch g xs := by
  induction xs with
  | nil => rfl
  | cons x l ih =>
    rw [batch,batch,← he,← ih]
    cases f x with
    | error _ => rfl
    | ok _ => cases batch f l <;> rfl

theorem filter_result {A B : Type} (f : A → B) (l : List (Option A)) :
    (l.filterMap id).map f = (l.map (Option.map f)).filterMap id := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp at ih ⊢ <;> exact ih

theorem batch_length {A B E : Type} {f : A → Except E B} {xs : List A} {ys : List B}
    (h : batch f xs = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x l ih =>
    rw [batch] at h
    cases he : f x with
    | error _ => simp [he,Except.bind] at h
    | ok y =>
      cases hw : batch f l with
      | error _ => simp [he,hw,Except.bind] at h
      | ok w =>
        simp only [he,hw,Except.bind,Except.ok.injEq] at h
        subst ys
        simp [ih hw]

variable {ι E : Type} {D : ι → Type}
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

def basic (c : Certificate D) : Proposals D := ⟨c.seed,c.maps.map Device.basic⟩

variable (lower : Solver) (L : Catalog D) (Q : Learning.Oracle E D) (X : List (Row D))

def one (s : Row D) (k : Key D) : Except E (Option (Table D)) :=
  (agreePair Q (before L.order k.1) k.1 k.2.1 k.2.2).bind fun q =>
    match q with
    | none => .ok none
    | some p =>
      (grow Q k.1 k.2.1 k.2.2 p L.indices).bind fun w =>
        learn lower L Q (sample X s) w k.1 k.2.1 k.2.2

theorem one_exact (s : Row D) (k : Key D) :
    (one lower L Q X s k).map (Option.map Device.basic) = oneMap lower L Q X s k := by
  unfold one oneMap
  cases agreePair Q (before L.order k.1) k.1 k.2.1 k.2.2 with
  | error _ => rfl
  | ok q =>
    cases q with
    | none => rfl
    | some p =>
      simp only [Except.bind]
      cases grow Q k.1 k.2.1 k.2.2 p L.indices with
      | error _ => rfl
      | ok w =>
        cases learn lower L Q (sample X s) w k.1 k.2.1 k.2.2 <;> rfl

def prepared : Except E (Certificate D) :=
  (Q.ask (emptyPins _)).bind fun q =>
    match q with
    | none => .ok ⟨none,[]⟩
    | some s =>
      (batch (one lower L Q X s) L.keys).bind fun fs =>
        .ok ⟨some s,fs.filterMap id⟩

theorem prepared_exact :
    (prepared lower L Q X).map basic = train lower L Q X := by
  unfold prepared train
  cases Q.ask (emptyPins _) with
  | error _ => rfl
  | ok q =>
    cases q with
    | none => rfl
    | some s =>
      simp only [Except.bind]
      rw [← batch_result _ _ _ (one_exact lower L Q X s)]
      cases batch (one lower L Q X s) L.keys with
      | error _ => rfl
      | ok fs => simp only [Except.map,basic,filter_result]

theorem prepared_length {c : Certificate D} (h : prepared lower L Q X = .ok c) :
    c.maps.length ≤ L.keys.length := by
  unfold prepared at h
  cases he : Q.ask (emptyPins _) with
  | error _ => simp [he,Except.bind] at h
  | ok q =>
    cases q with
    | none => simp [he,Except.bind] at h; subst c; exact Nat.zero_le _
    | some s =>
      cases hw : batch (one lower L Q X s) L.keys with
      | error _ => simp [he,hw,Except.bind] at h
      | ok fs =>
        simp [he,hw,Except.bind] at h
        subst c
        exact (List.length_filterMap_le _ _).trans (batch_length hw).le

end Holant.Oracle.Traceback
