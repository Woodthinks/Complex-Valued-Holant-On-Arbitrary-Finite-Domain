import Holant.MachineFibreReadRelay

/-! Use the physical retained ends and the two tips of each pure pair to
form the finite solver wiring. Renumbering preserves the entire contraction. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork
open Matrix Oracle.Chart Oracle.Tour
open scoped Classical
attribute [local instance] portFinite portDecidable

structure TypedFibre (K : Type) where
  V : Type
  R : Type
  J : Type
  retained : V → Type
  pairs : V → Type
  [sites : Fintype V]
  [regWires : Fintype R]
  [pureWires : Fintype J]
  [regPorts : ∀ v, Fintype (retained v)]
  [pairPorts : ∀ v, Fintype (pairs v)]
  p : (Σ v, retained v) ≃ R × Bool
  q : (Σ v, pairs v) × Bool ≃ J × Bool
  A : R → Type
  N : J → Type
  [regCarrier : ∀ e, Fintype (A e)]
  [regNonempty : ∀ e, Nonempty (A e)]
  [pureCarrier : ∀ e, Fintype (N e)]
  tags : R → Type
  [finiteTags : ∀ e, Fintype (tags e)]
  packet : ∀ e, tags e → Relay.Label (A e) K
  data : ∀ v, (∀ i : retained v, A (p ⟨v,i⟩).1) →
    (∀ j : pairs v, N (q (⟨v,j⟩,false)).1) → (∀ j : pairs v, N (q (⟨v,j⟩,true)).1) → K

attribute [instance] TypedFibre.sites TypedFibre.regWires TypedFibre.pureWires
  TypedFibre.regPorts TypedFibre.pairPorts TypedFibre.regCarrier TypedFibre.regNonempty
  TypedFibre.pureCarrier TypedFibre.finiteTags

namespace TypedFibre
variable {K : Type} (T : TypedFibre K)

abbrev site := Fintype.equivFin T.V
abbrev regWire := Fintype.equivFin T.R
abbrev pureWire := Fintype.equivFin T.J

abbrev regArity (v : Fin (Fintype.card T.V)) := Fintype.card (T.retained (T.site.symm v))
abbrev pureArity (v : Fin (Fintype.card T.V)) := Fintype.card (T.pairs (T.site.symm v))

def vertexPorts {A : Type} [Fintype A] (P : A → Type) [∀ a, Fintype (P a)] :
    (Σ v : Fin (Fintype.card A), Fin (Fintype.card (P ((Fintype.equivFin A).symm v)))) ≃ (Σ v, P v) :=
  Equiv.sigmaCongr (Fintype.equivFin A).symm (fun _ => (Fintype.equivFin _).symm)

abbrev orderedReg := vertexPorts T.retained
abbrev orderedPure := vertexPorts T.pairs

def regEnds : Wiring T.regArity (Fintype.card T.R) :=
  T.orderedReg.trans (T.p.trans ((T.regWire.prodCongr (Equiv.refl Bool)).trans
    (Equiv.sigmaEquivProd (Fin (Fintype.card T.R)) Bool).symm))

def pureEnds : ((Σ v, Fin (T.pureArity v)) × Bool) ≃ End (Fintype.card T.J) :=
  (T.orderedPure.prodCongr (Equiv.refl Bool)).trans (T.q.trans (T.pureWire.prodCongr (Equiv.refl Bool)))

def source [Field K] : Source K where
  v := Fintype.card T.V
  n := Fintype.card T.R
  r := T.regArity
  p := T.regEnds
  D := T.A ∘ T.regWire.symm
  I := T.tags ∘ T.regWire.symm
  df := fun _ => T.regCarrier _
  de := fun _ => Classical.decEq _
  dn := fun _ => T.regNonempty _
  tags := fun _ => T.finiteTags _
  Q := fun i => T.packet (T.regWire.symm i)
  f := fun _ _ => 0
  g := fun _ _ => 0
  scale := fun _ => 1

abbrev regPort (v : Fin (Fintype.card T.V)) := Fintype.equivFin (T.retained (T.site.symm v))
abbrev purePort (v : Fin (Fintype.card T.V)) := Fintype.equivFin (T.pairs (T.site.symm v))

theorem reg_index (v : Fin (Fintype.card T.V)) (j : T.retained (T.site.symm v)) :
    T.regWire.symm (T.regEnds ⟨v,T.regPort v j⟩).1 = (T.p ⟨T.site.symm v,j⟩).1 := by
  change T.regWire.symm (T.regWire (T.p ⟨T.site.symm v,(T.regPort v).symm (T.regPort v j)⟩).1) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem pure_index (v : Fin (Fintype.card T.V)) (j : T.pairs (T.site.symm v)) (b : Bool) :
    T.pureWire.symm (T.pureEnds (⟨v,T.purePort v j⟩,b)).1 = (T.q (⟨T.site.symm v,j⟩,b)).1 := by
  change T.pureWire.symm (T.pureWire (T.q (⟨T.site.symm v,(T.purePort v).symm (T.purePort v j)⟩,b)).1) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

abbrev pureWidth (e : Fin (Fintype.card T.J)) := Fintype.card (T.N (T.pureWire.symm e))

def regWord [Field K] (v : Fin (Fintype.card T.V)) (x : State T.source.p T.source.D v) :
    ∀ i : T.retained (T.site.symm v), T.A (T.p ⟨T.site.symm v,i⟩).1 :=
  fun i => cast (congrArg T.A (T.reg_index v i)) (x (T.regPort v i))

def pureWord (v : Fin (Fintype.card T.V)) (b : Bool)
    (x : ∀ j : Fin (T.pureArity v), Fin (T.pureWidth (T.pureEnds (⟨v,j⟩,b)).1)) :
    ∀ j : T.pairs (T.site.symm v), T.N (T.q (⟨T.site.symm v,j⟩,b)).1 :=
  fun j => cast (congrArg T.N (T.pure_index v j b)) ((Fintype.equivFin _).symm (x (T.purePort v j)))

def regCoordinates [Field K] (v : Fin (Fintype.card T.V)) :
    State T.source.p T.source.D v ≃ (∀ i : T.retained (T.site.symm v), T.A (T.p ⟨T.site.symm v,i⟩).1) :=
  (Equiv.piCongrLeft (Port T.source.p T.source.D v) (T.regPort v)).symm.trans
    (Equiv.piCongrRight fun i => Equiv.cast (congrArg T.A (T.reg_index v i)))

theorem regCoordinates_apply [Field K] (v : Fin (Fintype.card T.V)) (x : State T.source.p T.source.D v) :
    T.regCoordinates v x = T.regWord v x := by
  funext i
  rfl

def pureCoordinates (v : Fin (Fintype.card T.V)) (bit : Bool) :
    (∀ j : Fin (T.pureArity v), Fin (T.pureWidth (T.pureEnds (⟨v,j⟩,bit)).1)) ≃
      (∀ j : T.pairs (T.site.symm v), T.N (T.q (⟨T.site.symm v,j⟩,bit)).1) :=
  (Equiv.piCongrLeft (fun j : Fin (T.pureArity v) => Fin (T.pureWidth (T.pureEnds (⟨v,j⟩,bit)).1))
    (T.purePort v)).symm.trans (Equiv.piCongrRight fun j =>
      (Fintype.equivFin _).symm.trans (Equiv.cast (congrArg T.N (T.pure_index v j bit))))

theorem pureCoordinates_apply (v : Fin (Fintype.card T.V)) (bit : Bool)
    (x : ∀ j : Fin (T.pureArity v), Fin (T.pureWidth (T.pureEnds (⟨v,j⟩,bit)).1)) :
    T.pureCoordinates v bit x = T.pureWord v bit x := by
  funext j
  rfl

def fibre [Field K] : Fibre K where
  reg := T.source
  n := Fintype.card T.J
  w := T.pureWidth
  m := T.pureArity
  ports := T.pureEnds
  data := fun v x y z => T.data (T.site.symm v) (T.regWord v x) (T.pureWord v false y) (T.pureWord v true z)

def value [CommSemiring K] := ∑ x : ∀ e, T.A e, ∑ y : ∀ e, T.N e, ∏ v, T.data v
  (fun i => x (T.p ⟨v,i⟩).1) (fun j => y (T.q (⟨v,j⟩,false)).1) (fun j => y (T.q (⟨v,j⟩,true)).1)

theorem fibre_value [Field K] : T.fibre.value = T.value := by
  let a := Equiv.piCongrLeft T.A T.regWire.symm
  let b := (Equiv.piCongrRight (fun e : Fin (Fintype.card T.J) => (Fintype.equivFin (T.N (T.pureWire.symm e))).symm)).trans
    (Equiv.piCongrLeft T.N T.pureWire.symm)
  unfold Fibre.value value
  refine Fintype.sum_equiv a _ _ fun x => ?_
  refine Fintype.sum_equiv b _ _ fun y => ?_
  refine Fintype.prod_equiv T.site.symm _ _ fun v => ?_
  change T.data (T.site.symm v) (T.regWord v (read T.source.p x v))
    (T.pureWord v false (fun j => y (T.pureEnds (⟨v,j⟩,false)).1))
    (T.pureWord v true (fun j => y (T.pureEnds (⟨v,j⟩,true)).1)) = _
  have transport {E : Type} (F : E → Type) (f : ∀ e, F e) {s t : E} (eq : s = t) :
      cast (congrArg F eq) (f s) = f t := by subst t; rfl
  have rr (i : T.retained (T.site.symm v)) :
      T.regWord v (read T.source.p x v) i = a x (T.p ⟨T.site.symm v,i⟩).1 := by
    have h (e : Fin (Fintype.card T.R)) : a x (T.regWire.symm e) = x e :=
      Equiv.piCongrLeft_apply_apply _ _ _ _
    change cast (congrArg T.A (T.reg_index v i)) (x (T.regEnds ⟨v,T.regPort v i⟩).1) = _
    rw [← h]
    exact transport T.A (a x) (T.reg_index v i)
  have pp (bit : Bool) (j : T.pairs (T.site.symm v)) :
      T.pureWord v bit (fun j => y (T.pureEnds (⟨v,j⟩,bit)).1) j = b y (T.q (⟨T.site.symm v,j⟩,bit)).1 := by
    have h (e : Fin (Fintype.card T.J)) : b y (T.pureWire.symm e) = (Fintype.equivFin _).symm (y e) :=
      Equiv.piCongrLeft_apply_apply _ _ _ _
    change cast (congrArg T.N (T.pure_index v j bit))
      ((Fintype.equivFin _).symm (y (T.pureEnds (⟨v,T.purePort v j⟩,bit)).1)) = _
    rw [← h]
    exact transport T.N (b y) (T.pure_index v j bit)
  rw [funext rr,funext (pp false),funext (pp true)]

/-- The physical geometry and the two incidence maps are preserved by
entrywise specialization of the data and line projectors. -/
def map {L : Type} [CommSemiring K] [CommSemiring L] (u : K →+* L) : TypedFibre L where
  V := T.V
  R := T.R
  J := T.J
  retained := T.retained
  pairs := T.pairs
  sites := T.sites
  regWires := T.regWires
  pureWires := T.pureWires
  regPorts := T.regPorts
  pairPorts := T.pairPorts
  p := T.p
  q := T.q
  A := T.A
  N := T.N
  regCarrier := T.regCarrier
  regNonempty := T.regNonempty
  pureCarrier := T.pureCarrier
  tags := T.tags
  finiteTags := T.finiteTags
  packet := fun e j => (T.packet e j).map u
  data := fun v x y z => u (T.data v x y z)

theorem map_value {L : Type} [CommSemiring K] [CommSemiring L] (u : K →+* L) :
    (T.map u).value = u T.value := by
  simp only [value,map,map_sum,map_prod]
  rfl

theorem bounded [Field K] {d w : ℕ}
    (regWidth : ∀ e, Fintype.card (T.A e) ≤ d) (pureWidth : ∀ e, Fintype.card (T.N e) ≤ d)
    (arity : ∀ v, Fintype.card (T.retained v) ≤ w) (pairs : ∀ v, Fintype.card (T.pairs v) ≤ w) :
    T.fibre.Bounded d w :=
  ⟨fun e => regWidth (T.regWire.symm e),fun v => arity (T.site.symm v),
    fun e => pureWidth (T.pureWire.symm e),fun v => pairs (T.site.symm v)⟩

theorem fibre_active [Field K] (live : ∀ v, ∃ r x y, T.data v r x y ≠ 0) :
    ∀ v, ∃ z, Channel.Filtration.Rigid.Pieces.head (T.fibre.data v) z ≠ 0 := by
  intro v
  change Fin (Fintype.card T.V) at v
  obtain ⟨r,x,y,hr⟩ := live (T.site.symm v)
  refine ⟨⟨(T.regCoordinates v).symm r,(T.pureCoordinates v false).symm x,
    (T.pureCoordinates v true).symm y⟩,?_⟩
  change T.data (T.site.symm v) (T.regWord v ((T.regCoordinates v).symm r))
    (T.pureWord v false ((T.pureCoordinates v false).symm x))
    (T.pureWord v true ((T.pureCoordinates v true).symm y)) ≠ 0
  rw [← T.regCoordinates_apply,← T.pureCoordinates_apply,← T.pureCoordinates_apply,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact hr

variable {Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

abbrev Registered (v : T.V) := ∀ i : T.retained v, T.A (T.p ⟨v,i⟩).1
abbrev PairCarrier (v : T.V) (j : T.pairs v) (b : Bool) := T.N (T.q (⟨v,j⟩,b)).1

def pureLetter (v : Fin (Fintype.card T.V)) (j : Fin (T.pureArity v)) (b : Bool)
    (a : Fin (T.pureWidth (T.pureEnds (⟨v,j⟩,b)).1)) :
    T.PairCarrier (T.site.symm v) ((T.purePort v).symm j) b :=
  cast (congrArg T.N (T.pure_index v ((T.purePort v).symm j) b))
    ((Fintype.equivFin _).symm (cast (congrArg (fun l => Fin (T.pureWidth (T.pureEnds (⟨v,l⟩,b)).1))
      ((T.purePort v).apply_symm_apply j).symm) a))

omit [Field K] in
theorem pureLetter_word (v : Fin (Fintype.card T.V)) (i : Fin (T.pureArity v)) (b : Bool)
    (a : ∀ j : Fin (T.pureArity v), Fin (T.pureWidth (T.pureEnds (⟨v,j⟩,b)).1)) :
    T.pureLetter v i b (a i) = T.pureWord v b a ((T.purePort v).symm i) := by
  have transport {i j : Fin (T.pureArity v)} (e : i = j) :
      cast (congrArg (fun l => Fin (T.pureWidth (T.pureEnds (⟨v,l⟩,b)).1)) e) (a i) = a j := by
    subst j
    rfl
  unfold pureLetter pureWord
  exact congrArg (fun x => cast (congrArg T.N (T.pure_index v ((T.purePort v).symm i) b))
    ((Fintype.equivFin _).symm x)) (transport ((T.purePort v).apply_symm_apply i).symm)

open Oracle.Chart.Weyl Channel.Filtration.Rigid in
/-- The typed local product becomes a solver factor using the exact same
registered packet and the canonical finite addresses for pure pairs. -/
def localFactor (v : Fin (Fintype.card T.V))
    (r : T.Registered (T.site.symm v) → Ω)
    (M : ∀ j : T.pairs (T.site.symm v), Matrix
      (T.PairCarrier (T.site.symm v) j true) (T.PairCarrier (T.site.symm v) j false) Ω)
    (prod : ∀ q x y, algebraMap K Ω (T.data (T.site.symm v) q x y) = r q * ∏ j, M j (y j) (x j))
    (tested : Tested (resolution T.source.p (T.source.change (algebraMap K Ω)) v) (r ∘ T.regWord v)) :
    Fibre.LocalFactor T.fibre Ω v := by
  refine ⟨r ∘ T.regWord v,fun j => (M ((T.purePort v).symm j)).submatrix (T.pureLetter v j true)
    (T.pureLetter v j false),?_,tested⟩
  intro q x y
  change State T.source.p T.source.D v at q
  change (∀ j : Fin (T.pureArity v), Fin (T.pureWidth (T.pureEnds (⟨v,j⟩,false)).1)) at x
  change (∀ j : Fin (T.pureArity v), Fin (T.pureWidth (T.pureEnds (⟨v,j⟩,true)).1)) at y
  rw [show T.fibre.data v q x y = T.data (T.site.symm v) (T.regWord v q) (T.pureWord v false x)
    (T.pureWord v true y) from rfl,prod]
  apply congrArg (r (T.regWord v q) * ·)
  symm
  apply Fintype.prod_equiv (T.purePort v).symm
  intro i
  change M ((T.purePort v).symm i) (T.pureLetter v i true (y i)) (T.pureLetter v i false (x i)) = _
  exact congrArg₂ (M ((T.purePort v).symm i)) (T.pureLetter_word v i true y) (T.pureLetter_word v i false x)

end TypedFibre
end Holant.Quadratic.Mixed.WeylNetwork
