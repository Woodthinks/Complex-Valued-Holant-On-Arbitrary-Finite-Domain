import Holant.QuadraticGenerators

/-!
# Imposing affine support equations on a finite abelian group

Start with generators and the order. Each equation labels cosets of a subgroup
by at most b colors and specifies a target color. To impose the next equation,
search representatives on the current cell, translate by one that works and
pass to the kernel. Empty fibers are detected by the same bounded search.
The algorithm accesses group elements only through generators and arithmetic.
-/

set_option autoImplicit false

namespace Holant.Quadratic

variable {G : Type} [AddCommGroup G] {b : ℕ}

structure Equation (G : Type) [AddCommGroup G] (b : ℕ) where
  C : Type
  [dec : DecidableEq C]
  code : Coloring G C
  bound : code.Bounded b
  target : C

attribute [instance] Equation.dec

def Equation.Holds (E : Equation G b) (z : G) : Prop := E.code.color z = E.target

/-- An affine set with an explicit parametrization. -/
structure Cell (G : Type) [AddCommGroup G] where
  A : Type
  [group : AddCommGroup A]
  offset : G
  linear : A →+ G
  inj : Function.Injective linear
  L : List A
  span : Spans L
  order : ℕ

attribute [instance] Cell.group

namespace Cell

variable (S : Cell G) (E : Equation G b)

def start (L : List G) (hl : Spans L) (n : ℕ) : Cell G where
  A := G
  offset := 0
  linear := AddMonoidHom.id _
  inj := Function.injective_id
  L := L
  span := hl
  order := n

def point (z : S.A) := S.offset + S.linear z

theorem point_injective : Function.Injective S.point :=
  fun _ _ h => S.inj (add_left_cancel h)

theorem finite [Finite G] : Finite S.A := Finite.of_injective _ S.inj

def Contains (z : G) : Prop := ∃ u, S.point u = z

theorem start_contains (L : List G) (hl : Spans L) (n : ℕ) (z : G) :
    (start L hl n).Contains z := ⟨z,zero_add z⟩

theorem point_sub (u v : S.A) : S.point u - S.point v = S.linear (u-v) := by
  rw [map_sub,point,point]
  abel

def pullback : Coloring S.A E.C where
  color := fun z => E.code.color (S.point z)
  kernel := E.code.kernel.comap S.linear
  sub_mem_kernel y z := by
    change S.linear (y-z) ∈ E.code.kernel ↔ E.code.color (S.point y) = E.code.color (S.point z)
    rw [← S.point_sub,E.code.sub_mem_kernel]

theorem pullback_bound : (S.pullback E).Bounded b := by
  intro s hs
  apply E.bound
  intro c hc
  obtain ⟨u,hu⟩ := hs c hc
  exact ⟨S.point u,hu⟩

def find : Option S.A :=
  ((S.pullback E).reps S.L b).find? fun x => decide ((S.pullback E).color x = E.target)

theorem find_valid {x : S.A} (h : S.find E = some x) : E.Holds (S.point x) := by
  unfold find at h
  change (S.pullback E).color x = E.target
  simpa only [decide_eq_true_eq] using List.find?_some h

theorem find_none (h : S.find E = none) (z : G) (hz : S.Contains z) : ¬ E.Holds z := by
  obtain ⟨u,rfl⟩ := hz
  obtain ⟨a,ha,he⟩ := (S.pullback E).cover S.L (S.pullback_bound E) S.span u
  unfold find at h
  exact fun he' => List.find?_eq_none.mp h a ha (decide_eq_true (he.trans he'))

def cut (x : S.A) : Cell G where
  A := (S.pullback E).kernel
  offset := S.point x
  linear := S.linear.comp (S.pullback E).kernel.subtype
  inj := S.inj.comp Subtype.val_injective
  L := (S.pullback E).generators S.L
    ((S.pullback E).cover S.L (S.pullback_bound E) S.span)
  span := (S.pullback E).generators_span S.L
    ((S.pullback E).cover S.L (S.pullback_bound E) S.span) S.span
  order := S.order / ((S.pullback E).reps S.L b).length

theorem cut_point (x : S.A) (u : (S.pullback E).kernel) :
    (S.cut E x).point u = S.point (x+u) := by
  change S.point x + S.linear u = _
  rw [point,point,map_add,add_assoc]

theorem cut_correct {x : S.A} (hx : E.Holds (S.point x)) (z : G) :
    (S.cut E x).Contains z ↔ S.Contains z ∧ E.Holds z := by
  constructor
  · rintro ⟨u,rfl⟩
    change ↥(S.pullback E).kernel at u
    exact ⟨⟨x+u.val,(S.cut_point E x u).symm⟩,by
      rw [S.cut_point]
      apply Eq.trans _ hx
      apply ((S.pullback E).sub_mem_kernel (x+u.val) x).mp
      rw [add_sub_cancel_left]
      exact u.property⟩
  · rintro ⟨⟨v,rfl⟩,hv⟩
    have hu : v-x ∈ (S.pullback E).kernel :=
      ((S.pullback E).sub_mem_kernel _ _).mpr (Eq.trans hv (Eq.symm hx))
    refine ⟨⟨v-x,hu⟩,?_⟩
    rw [S.cut_point]
    exact congrArg S.point (add_sub_cancel _ _)

theorem cut_length (x : S.A) : (S.cut E x).L.length ≤ S.L.length + (b+1)^2 := by
  change ((S.pullback E).generators _ _).length ≤ _
  rw [Coloring.generators_length]
  exact Nat.add_le_add_left (Nat.pow_le_pow_left
    (Nat.succ_le_succ ((S.pullback E).reps_length S.L (S.pullback_bound E) b)) 2) _

def Counted : Prop := S.order = Nat.card S.A

theorem cut_counted [Finite G] (h : S.Counted) (x : S.A) : (S.cut E x).Counted := by
  classical
  let ha : Finite S.A := S.finite
  let fa : Fintype S.A := Fintype.ofFinite _
  let fk : Fintype (S.pullback E).kernel := Fintype.ofFinite _
  change S.order / _ = Nat.card (S.pullback E).kernel
  rw [show S.order = Nat.card S.A from h,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact (S.pullback E).kernel_card S.L (S.pullback_bound E) S.span


def solve : List (Equation G b) → Cell G → Option (Cell G)
  | [], S => some S
  | E :: Es, S => match S.find E with
    | none => none
    | some x => solve Es (S.cut E x)

/-- The returned parametrization covers exactly all simultaneous solutions,
with group order updated by division and a linearly growing generating list. -/
theorem solve_correct [Finite G] (h : S.Counted) (Es : List (Equation G b)) :
    match solve Es S with
    | none => ∀ z, S.Contains z → ¬ (∀ E ∈ Es, E.Holds z)
    | some T => T.Counted ∧ T.L.length ≤ S.L.length + Es.length * (b+1)^2 ∧
        ∀ z, T.Contains z ↔ S.Contains z ∧ ∀ E ∈ Es, E.Holds z := by
  induction Es generalizing S with
  | nil => simp [solve,h]
  | cons E Es ih =>
    rw [solve]
    cases hs : S.find E with
    | none =>
      exact fun z hz hall => S.find_none E hs z hz (hall E List.mem_cons_self)
    | some x =>
      have hx := S.find_valid E hs
      have hrc := ih (S.cut E x) (S.cut_counted E h x)
      dsimp only
      cases hr : solve Es (S.cut E x) with
      | none =>
        rw [hr] at hrc
        intro z hz hall
        exact hrc z ((S.cut_correct E hx z).mpr ⟨hz,hall E List.mem_cons_self⟩)
          (fun D hD => hall D (List.mem_cons_of_mem _ hD))
      | some T =>
        rw [hr] at hrc
        obtain ⟨hc,hl,hw⟩ := hrc
        refine ⟨hc,hl.trans ?_,?_⟩
        · refine (Nat.add_le_add_right (S.cut_length E x) _).trans ?_
          rw [List.length_cons,Nat.succ_mul]
          exact le_of_eq (by ac_rfl)
        · intro z
          rw [hw,S.cut_correct E hx]
          simp only [List.forall_mem_cons,and_assoc]

theorem start_counted {L : List G} (hl : Spans L) {n : ℕ} (hn : n = Nat.card G) :
    (start L hl n).Counted := hn

end Cell

end Holant.Quadratic

