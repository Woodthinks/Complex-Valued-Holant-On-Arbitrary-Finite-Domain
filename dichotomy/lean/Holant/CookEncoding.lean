import Holant.CookCircuit
import Holant.MachinePacking

/-!
# Circuit serialization

Every record uses the same self-delimiting field format as the Holant
encoding. Truth tables are lists of literal assignments, not indices into
a nonuniform family. All copies of a gate or layer occupy actual bits.
-/

set_option autoImplicit false

namespace Holant.Cook
open Oracle
open Holant.Encoding (push pack unary vector push_eq unary_eq vector_injective pack_injective)

variable {X Y : Type} {n m k : ℕ}

def pairCode (f : X → Word) (g : Y → Word) (p : X × Y) : Word :=
  push (f p.1) (g p.2)

theorem pair_inj {f : X → Word} {g : Y → Word}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (pairCode f g) := by
  intro a b e
  obtain ⟨h₁,h₂⟩ := push_eq.mp e
  exact Prod.ext (hf h₁) (hg h₂)

def fields (f : X → Word) (xs : List X) : Word := pack (xs.map f)

theorem fields_inj {f : X → Word} (hf : Function.Injective f) :
    Function.Injective (fields f) := by
  intro a b h
  have e := pack_injective h
  exact (List.map_injective_iff.mpr hf) e

def tuple (f : X → Word) (x : Fin n → X) := vector fun i => f (x i)

theorem tuple_inj {f : X → Word} (hf : Function.Injective f) :
    Function.Injective (tuple (n := n) f) := by
  intro a b h
  exact funext fun i => hf (congrFun (vector_injective h) i)

def bit (b : Bool) : Word := [b]
def literal : Option Bool → Word
  | none => []
  | some b => [b]

theorem bit_inj : Function.Injective bit := by intro a b h; exact (List.cons.inj h).1

theorem literal_inj : Function.Injective literal := by
  rintro (_|a) (_|b) <;> simp [literal]

def bankCode : Bank m → Word := tuple (pairCode bit bit)

def mintermCode : Window n m → Word := pairCode bit (pairCode (tuple bit)
  (pairCode bankCode (pairCode bankCode (pairCode bankCode bankCode))))

theorem bank_inj : Function.Injective (bankCode (m := m)) :=
  tuple_inj (pair_inj bit_inj bit_inj)

theorem minterm_inj : Function.Injective (mintermCode (n := n) (m := m)) :=
  pair_inj bit_inj (pair_inj (tuple_inj bit_inj)
    (pair_inj bank_inj (pair_inj bank_inj (pair_inj bank_inj bank_inj))))

def gateCode : Gate n m → Word := fields mintermCode

theorem gate_inj : Function.Injective (gateCode (n := n) (m := m)) := fields_inj minterm_inj

def layerCode (L : Layer n m k) : Word :=
  push (tuple gateCode L.shared) (tuple (tuple (pairCode gateCode gateCode)) L.data)

theorem layer_inj : Function.Injective (layerCode (n := n) (m := m) (k := k)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  obtain ⟨h₁,h₂⟩ := push_eq.mp e
  have hac : a = c := tuple_inj gate_inj h₁
  have hbd : b = d := tuple_inj (tuple_inj (pair_inj gate_inj gate_inj)) h₂
  rw [hac,hbd]

def netCode (N : Net n m k) : Word :=
  push (tuple bit N.shared)
    (push (tuple (fields literal) N.inputs)
      (push (fields layerCode N.layers) (gateCode N.output)))

theorem net_inj : Function.Injective (netCode (n := n) (m := m) (k := k)) := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ q
  obtain ⟨h₁,t⟩ := push_eq.mp q
  obtain ⟨h₂,t⟩ := push_eq.mp t
  obtain ⟨h₃,h₄⟩ := push_eq.mp t
  have hae : a = e := tuple_inj bit_inj h₁
  have hbf : b = f := tuple_inj (fields_inj literal_inj) h₂
  have hcg : c = g := fields_inj layer_inj h₃
  have hdh : d = h := gate_inj h₄
  rw [hae,hbf,hcg,hdh]

def encode : Circuit → Word
  | ⟨n,m,k,t,N⟩ => push (unary n) (push (unary m) (push (unary k) (push (unary t) (netCode N))))

theorem encode_injective : Function.Injective encode := by
  rintro ⟨n,m,k,v,N⟩ ⟨n',m',k',v',N'⟩ e
  obtain ⟨hn,t⟩ := push_eq.mp e
  obtain ⟨hm,t⟩ := push_eq.mp t
  obtain ⟨hk,t⟩ := push_eq.mp t
  obtain ⟨hv,he⟩ := push_eq.mp t
  have e₁ : n = n' := unary_eq.mp hn
  have e₂ : m = m' := unary_eq.mp hm
  have e₃ : k = k' := unary_eq.mp hk
  have e₄ : v = v' := unary_eq.mp hv
  subst n' m' k' v'
  rw [net_inj he]

theorem valid : ∃ A, Matches encode target A :=
  has_completion_iff.mpr (fun _ _ e => congrArg _ (encode_injective e))

end Holant.Cook

