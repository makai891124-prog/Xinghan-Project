import Helix

/-!
Binary signed basis model for a coherently routed, fixed sequence.
Both arms use the same pulse at every step, including its common sign.
X always acts on the data wire. For Z, the reference arm exchanges
the data and dummy wires before and after the pulse. Ideal swaps carry
no extra phase. The model requires access to the classical gate type.
The shared word is fixed within a trial. No path information escapes.
The readout uses integer amplitudes scaled by two as in Chronology.
-/
namespace Routing
open Chronology

/-- Data bit, dummy bit, sign of a signed basis ket. -/
structure Ket where
  data : Bool
  aux : Bool
  neg : Bool
  deriving DecidableEq, Repr

abbrev Pulse := Gate × Bool

def exchange (r : Ket) : Ket := ⟨r.aux,r.data,r.neg⟩

def localGate (p : Pulse) (r : Ket) : Ket :=
  let out := act (rephase (step p.1) p.2) (r.data,r.neg)
  ⟨out.1,r.aux,out.2⟩

/-- true selects the signal arm, false the reference arm. -/
def route (signal : Bool) (p : Pulse) (r : Ket) : Ket :=
  if !signal && p.1 == .Z then exchange (localGate p (exchange r))
  else localGate p r

def run (signal : Bool) : List Pulse → Ket → Ket
  | [], r => r
  | p::w, r => run signal w (route signal p r)

def common : List Pulse → Bool
  | [] => false
  | p::w => p.2 ^^ common w

def ideal (w : List Pulse) : Lift := word (w.map Prod.fst)

/-- Closed form for arbitrary basis input and common sign k. -/
def formula (signal k : Bool) (a : Lift) (r : Ket) : Ket :=
  ⟨r.data ^^ a.x, r.aux, ((r.neg ^^ k) ^^ (signal && a.s)) ^^
    (a.z && (if signal then r.data else r.aux))⟩

theorem prepend (signal k : Bool) (a : Lift) (p : Pulse) (r : Ket) :
    formula signal k a (route signal p r) =
    formula signal (p.2 ^^ k) (seq (step p.1) a) r := by
  rcases p with ⟨g,h⟩
  rcases a with ⟨x,z,s⟩
  rcases r with ⟨i,j,n⟩
  cases signal <;> cases g <;> cases z <;> cases i <;> cases j <;>
    simp [formula,route,exchange,localGate,act,rephase,step,seq] <;> grind

theorem arbitrary_input (signal : Bool) (w : List Pulse) (r : Ket) :
    run signal w r = formula signal (common w) (ideal w) r := by
  induction w generalizing r with
  | nil => simp [run,formula,ideal,common,word,empty]
  | cons p w ih =>
    rw [run,ih,prepend]
    rfl

def start : Ket := ⟨false,false,false⟩

/-- In both arms the same data bit is returned and the dummy is reset.
The relative sign equals the sign of the ideal chronological product. -/
theorem terminal (w : List Pulse) :
    run false w start = ⟨(ideal w).x,false,common w⟩ ∧
    run true w start = ⟨(ideal w).x,false,common w ^^ (ideal w).s⟩ := by
  simp [arbitrary_input,formula,start]

def output (w : List Pulse) : Bool × (Int × Int) :=
  let r := run false w start
  let s := run true w start
  (r.data,ports r.neg s.neg)

theorem ports_calibrated (w : List Pulse) :
    (output w).1 = (ideal w).x ∧
    (output w).2 = (if (ideal w).s then (0,2 * signAmp (common w))
                    else (2 * signAmp (common w),0)) := by
  obtain ⟨h₀,h₁⟩ := terminal w
  unfold output
  rw [h₀,h₁]
  cases (ideal w).s <;> cases (common w) <;> simp [ports,signAmp]

/-- For a four-letter sequence only, data = 0 heralds a closed word.
The second port alone could also click for an open word. -/
def minusEvent (w : List Pulse) : Prop :=
  (output w).1 = false ∧ (output w).2.2.natAbs = 2

theorem readout (w : List Pulse) :
    minusEvent w ↔ (ideal w).x = false ∧ (ideal w).s = true := by
  obtain ⟨e,h⟩ := ports_calibrated w
  unfold minusEvent
  rw [e,h]
  cases (ideal w).s <;> cases common w <;> simp [signAmp]

def four (a b c d : Bool) (ph : Fin 4 → Bool) : List Pulse :=
  [(Helix.letter a,ph 0),(Helix.letter b,ph 1),
   (Helix.letter c,ph 2),(Helix.letter d,ph 3)]

theorem four_projection (a b c d : Bool) (ph : Fin 4 → Bool) :
    ideal (four a b c d ph) = Helix.tour a b c d := rfl

theorem four_diagonal (a b c d : Bool) :
    (Helix.tour a b c d).x = (a ^^ b ^^ c ^^ d) ∧
    (Helix.tour a b c d).z = (Helix.tour a b c d).x := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem open_four (a b c d : Bool) (ph : Fin 4 → Bool) :
    (output (four a b c d ph)).1 = true ↔ key (Helix.tour a b c d) ≠ key empty := by
  rw [(ports_calibrated _).1,four_projection,(four_diagonal a b c d).1,Helix.not_closed]

theorem minus_four (a b c d : Bool) (ph : Fin 4 → Bool) :
    minusEvent (four a b c d ph) ↔ Helix.negative (Helix.tour a b c d) := by
  rw [readout,four_projection]
  simp [Helix.negative,key,empty,(four_diagonal a b c d).2]

theorem alternating_four (a b c d : Bool) (ph : Fin 4 → Bool) :
    minusEvent (four a b c d ph) ↔ Helix.alt a b c d :=
  (minus_four a b c d ph).trans (Helix.negative_iff a b c d)

/-- The quantifier is over all retained rows, not over sampled trials. -/
theorem no_click_iff {Q : Type} (a b c d : Geodesic.Profile Q) (ph : Q → Fin 4 → Bool) :
    (∀ i, ¬ minusEvent (four (a i) (b i) (c i) (d i) (ph i))) ↔
    ∃ p, Geodesic.between a p c ∧ Geodesic.between b p d := by
  simp only [minus_four,Helix.no_negative_iff]

end Routing

