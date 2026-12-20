import Holant.MachineFibreSampleColumn
import Holant.MachineFibrePhysicalAnswer

/-! A two-letter read can use a vertex repeatedly. Its two changing digits
are specified by distinct formal ends, not by the name of the vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout
open Oracle Matrix Quadratic.Mixed.WeylNetwork
open scoped Classical
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

variable {D U V E : Type} {s : Data D} {a : ℕ}

structure MovingDigits (read : U → V → E → ℕ) (x y : E) (l : U → ℕ) (r : V → ℕ) : Prop where
  first : ∀ u v,read u v x = l u
  last : ∀ u v,read u v y = r v
  fixed : ∀ e,e ≠ x → e ≠ y → ∀ u v u' v',read u v e = read u' v' e

theorem MovingDigits.flip {read : U → V → E → ℕ} {x y : E} {l : U → ℕ} {r : V → ℕ}
    (h : MovingDigits read x y l r) :
    MovingDigits (fun v u => read u v) y x r l :=
  ⟨fun v u => h.last u v,fun v u => h.first u v,fun e f g v u b a => h.fixed e g f u v a b⟩

variable (G : PhysicalLayout s a) (v : Fin (vertexCount (d:=s)))

theorem register_ne_pair (r : Fin (G.regArity v)) (i : Fin (G.pureArity v)) (b : Bool) :
    (G.regTip v r).val ≠ G.pairEnd v i b := by
  intro eq
  have hit := (G.regTip v r).property.1
  rw [eq] at hit
  exact G.disjoint _ hit (G.pairEnd_pure v i b)

theorem pairEnd_ne {i j : Fin (G.pureArity v)} (h : i ≠ j) (b c : Bool) :
    G.pairEnd v i b ≠ G.pairEnd v j c := by
  intro eq
  have side := congrArg Prod.snd eq
  have same : G.pureWiring (⟨v,i⟩,b) = G.pureWiring (⟨v,j⟩,c) :=
    Prod.ext (congrArg G.pureBook.order (Subtype.ext (congrArg Prod.fst eq))) side
  have sites := congrArg Prod.fst (G.pureWiring.injective same)
  exact h (eq_of_heq (Sigma.mk.inj sites).2)

namespace HeadPacketReads

variable {X : Type} [Fintype D] {enc : X → Word} {S : X → Data D} {w : ℕ}
  {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K} {L : ∀ x,PhysicalLayout (S x) a}
  (P : HeadPacketReads enc e L w) (x : X) (i : Fin (vertexCount (d:=S x)))

def KeyDigits (k : (P.fibre x).Key i) (d : FormalEnd (S x) a → ℕ) : Prop :=
  (∀ j,(k.1 j).val = d ((L x).regTip i j).val) ∧
  (∀ j,(k.2.1 j).val = d ((L x).pairEnd i j false)) ∧
  (∀ j,(k.2.2 j).val = d ((L x).pairEnd i j true))

omit [Fintype D] in
theorem sample_of_digits (j : Fin ((L x).pureArity i)) (c : P.Coefficients)
    (M : Matrix U V (K x)) (l : U → (P.fibre x).A i j) (r : V → (P.fibre x).H i j)
    (d : U → V → FormalEnd (S x) a → ℕ)
    (motion : MovingDigits d ((L x).pairEnd i j false) ((L x).pairEnd i j true)
      (fun u => (l u).val) (fun v => (r v).val))
    (values : ∀ u v,∃ k : (P.fibre x).Key i,c x i k = M u v ∧ P.KeyDigits x i k (d u v)) :
    (P.filled c x).ColumnSample i j M l r := by
  choose k hk read using values
  refine ⟨k,hk,fun u v => Fin.ext (((read u v).2.1 j).trans (motion.first u v)),
    fun u v => Fin.ext (((read u v).2.2 j).trans (motion.last u v)),?_⟩
  intro u v u' v'
  constructor
  · funext t
    exact Fin.ext (((read u v).1 t).trans ((motion.fixed _
      ((L x).register_ne_pair i t j false) ((L x).register_ne_pair i t j true)
      u v u' v').trans ((read u' v').1 t).symm))
  · intro t ht
    have stable (b : Bool) := motion.fixed _ ((L x).pairEnd_ne i ht b false)
      ((L x).pairEnd_ne i ht b true) u v u' v'
    exact ⟨Fin.ext (((read u v).2.1 t).trans ((stable false).trans ((read u' v').2.1 t).symm)),
      Fin.ext (((read u v).2.2 t).trans ((stable true).trans ((read u' v').2.2 t).symm))⟩

end HeadPacketReads
end Holant.Channel.Filtration.Data.PhysicalLayout
