import Framework.Connected

/-! Read two coordinates from signed and exchange edges. Arbitrary equal
edges are handled by the same theorem with a local choice of conjugation. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Framework.Realification
open scoped ComplexConjugate
variable {I V E D : Type} {r : I → ℕ} (G : Wiring r V E Empty)
  (f : (i : I) → (Fin (r i) → D) → ℂ)

def signedFor (s : V → Bool) (e : E) : Wire :=
  if s (owner G (e,true)) = s (owner G (e,false)) then .signed else .plain

theorem prescribed (s : V → Bool) : Valid G (signedFor G s) s := by
  intro e
  unfold signedFor
  cases s (owner G (e,true)) <;> cases s (owner G (e,false)) <;> rfl

def tag (α : ℂ) (i : I) (x : Fin (r i) → D) := α * f i x

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype D]

omit [DecidableEq V] in
theorem mixed_tag (s : V → Bool) (α : ℂ) :
    mixed G (tag f α) s = (∏ i, twist (s i) α) * mixed G f s := by
  simp only [mixed,original,tag,map_mul,Finset.prod_mul_distrib,Finset.mul_sum]

omit [DecidableEq V] in
theorem unsigned : mixed G f (fun _ => false) = G.eval f Empty.elim := by
  rfl

variable [Nonempty V] [DecidableEq D]

theorem free_choice (c : Connected G) (s : V → Bool) (α : ℂ) :
    answer G (tag f α) (signedFor G s) =
      ((2 * ((∏ i, twist (s i) α) * mixed G f s).re : ℝ) : ℂ) := by
  have h : multiplier G (signedFor G s) s = 1 := by
    unfold multiplier
    refine Finset.prod_eq_one fun i _ => ?_
    unfold signedFor
    split <;> rfl
  rw [two_sectors G _ c (prescribed G s),contribution,h,mul_one,mixed_tag]

theorem fixed_tag (c : Connected G) (α : ℂ) :
    answer G (tag f α) (fun _ => .signed) =
      ((2 * (α ^ Fintype.card V * G.eval f Empty.elim).re : ℝ) : ℂ) := by
  have h := free_choice G f c (fun _ => false) α
  have e : signedFor G (fun _ => false) = fun _ => .signed := by funext; rfl
  simpa only [e,plus,Finset.prod_const,Finset.card_univ,unsigned] using h

def query (S : Finset E) (e : E) : Wire := if e ∈ S then .exchange else .signed

theorem exchange (c : Connected G) (S : Finset E) :
    answer G f (query S) =
      ((2 * (Complex.I ^ S.card * G.eval f Empty.elim).re : ℝ) : ℂ) := by
  have a : Valid G (query S) (fun _ => false) := by
    intro e
    unfold query
    split <;> rfl
  have b : multiplier G (query S) (fun _ => false) = Complex.I ^ S.card := by
    have h (e : E) : (query S e).phase false = if e ∈ S then Complex.I else 1 := by
      unfold query
      split <;> rfl
    simp only [multiplier,h,← Finset.prod_filter]
    simp
  rw [two_sectors G f c a,contribution,b,unsigned,mul_comm (G.eval f Empty.elim)]

/-- On a component with an edge, the two responses recover the full
complex evaluation of the original arbitrary-arity wiring. -/
theorem two_queries (c : Connected G) (e : E) :
    (answer G f (query ∅) - answer G f (query {e}) * Complex.I) / 2 =
      G.eval f Empty.elim := by
  rw [exchange G f c,exchange G f c]
  simp only [Finset.card_empty,Finset.card_singleton,pow_zero,pow_one,one_mul,
    Complex.I_mul_re]
  push_cast
  conv => rhs; rw [← Complex.re_add_im (G.eval f Empty.elim)]
  ring

end Holant.Framework.Realification
