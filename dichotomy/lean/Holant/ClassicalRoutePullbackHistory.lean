import Holant.ClassicalRoutePhaseHistory
import Holant.ClassicalRoutePullback

/-! Pull both endpoint phases of each visit to the initial slot of the
actual path. The recorded prefixes identify precisely which visits
contribute each pulled phase. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection} {A : W.Diagonal r}
  {f g : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {x y : W.Point} {M T : Matrix (SpaceAt x) (SpaceAt y) ℂ} {n : ℕ}
  {P Q : ∀ x : W.Point, Op (SpaceAt x)}

omit [DecidableEq D] in
theorem CountedTravel.travel (g : CountedTravel W f x y M n) : W.Travel f x y M := by
  induction g with
  | start => exact .refl _
  | next _ t ih => exact ih.append t.travel

structure PulledPhase (A : W.Diagonal r) (f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ)
    (x : W.Point) (P Q : ∀ x : W.Point, Op (SpaceAt x)) where
  point : W.Point
  length : ℕ
  exit : Bool
  transfer : Matrix (SpaceAt x) (SpaceAt point) ℂ
  path : CountedTravel W f x point transfer length
  angle : SpaceAt x → ℝ
  toral : angle ∈ weightSpace A x
  equation : angleGate (coordinates A x) angle * transfer = transfer * (if exit then Q point else P point)

def PulledPhase.address (p : PulledPhase A f x P Q) : ℕ × Bool := (p.length,p.exit)
def PulledPhase.operator (p : PulledPhase A f x P Q) : Op (SpaceAt x) := angleGate (coordinates A x) p.angle

theorem PhaseHistory.pull_phases (H : Pauli.Physical S) (w u : ∀ v, Directions (r.localDirections v))
    (ha : W.Dual r A)
    (hP : ∀ x, ∃ p ∈ weightSpace A x, P x = angleGate (coordinates A x) p)
    (hQ : ∀ x, ∃ q ∈ weightSpace A x, Q x = angleGate (coordinates A x) q)
    (h : PhaseHistory W (r.updated w u) g P Q x y M T n) :
    ∃ (ps : List (PulledPhase A (r.updated w u) x P Q)) (c : ℂ), c ≠ 0 ∧
      ps.map PulledPhase.address = (List.range n).flatMap (fun i => [(i,false),(i+1,true)]) ∧
      T = c • ((ps.map PulledPhase.operator).prod * M) := by
  induction h with
  | start => exact ⟨[],1,one_ne_zero,rfl,by simp⟩
  | @next y z M T B E n c h old new hc hEq ih =>
    obtain ⟨ps,d,hd,hps,hT⟩ := ih
    obtain ⟨p,hp,heP⟩ := hP y
    obtain ⟨q,hq,heQ⟩ := hQ z
    obtain ⟨p',hp',hpEq⟩ := h.original.travel.pullback_phase H w u ha hp
    obtain ⟨q',hq',hqEq⟩ := (h.original.next old).travel.pullback_phase H w u ha hq
    let a : PulledPhase A (r.updated w u) x P Q :=
      ⟨y,n,false,M,h.original,p',hp',by rw [heP]; exact hpEq⟩
    let b : PulledPhase A (r.updated w u) x P Q :=
      ⟨z,n+1,true,M*B,h.original.next old,q',hq',by rw [heQ]; exact hqEq⟩
    refine ⟨ps ++ [a,b],d*c,mul_ne_zero hd hc,?_,?_⟩
    · rw [List.map_append,hps,List.range_succ,List.flatMap_append]
      rfl
    have ep : a.operator * M = M * P y := a.equation
    have eq : b.operator * (M*B) = (M*B) * Q z := b.equation
    calc
      T*E = (d*c) • ((ps.map PulledPhase.operator).prod * ((M*P y)*B*Q z)) := by
        rw [hT,hEq,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
        simp only [Matrix.mul_assoc]
      _ = (d*c) • ((ps.map PulledPhase.operator).prod * (a.operator * ((M*B)*Q z))) := by
        rw [← ep]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [← eq,List.map_append,List.prod_append]
        simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Matrix.mul_one,Matrix.mul_assoc]

end Holant.Pauli.Sites.Selection
