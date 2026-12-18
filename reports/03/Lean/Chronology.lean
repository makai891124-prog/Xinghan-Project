import Std

/-!
Words are executed left to right. The signed lift (x,z,s) denotes
(-1)^s X^x Z^z, so 'seq u v' acts as the matrix v times the matrix u.
The operational model allows two *coherently routed* orders of the same
two gates. It never reads an isolated global phase. No dynamics between
letters is assumed. Duration weights, if supplied, are external.
-/
namespace Chronology

structure Lift where
  x : Bool
  z : Bool
  s : Bool
  deriving DecidableEq, Repr

abbrev Axis := Bool × Bool
def key (a : Lift) : Axis := (a.x,a.z)
def empty : Lift := ⟨false,false,false⟩
def rephase (a : Lift) (d : Bool) : Lift := {a with s := a.s ^^ d}

def seq (a b : Lift) : Lift :=
  ⟨a.x ^^ b.x, a.z ^^ b.z, (a.s ^^ b.s) ^^ (a.x && b.z)⟩

/-- (basis index, negative amplitude?) on a signed computational basis vector. -/
def act (a : Lift) (r : Bool × Bool) : Bool × Bool :=
  (r.1 ^^ a.x, (r.2 ^^ a.s) ^^ (a.z && r.1))

theorem execute (a b : Lift) (r : Bool × Bool) :
    act (seq a b) r = act b (act a r) := by
  rcases a with ⟨x,z,s⟩
  rcases b with ⟨u,v,t⟩
  rcases r with ⟨i,j⟩
  simp only [act, seq, Prod.mk.injEq, Bool.xor_assoc]
  cases x <;> cases z <;> cases v <;> cases i <;>
    simp <;> grind

theorem seq_assoc (a b c : Lift) : seq (seq a b) c = seq a (seq b c) := by
  rcases a with ⟨x,z,s⟩
  rcases b with ⟨u,v,t⟩
  rcases c with ⟨g,h,r⟩
  cases x <;> cases u <;> cases v <;> cases h <;>
    simp [seq] <;> grind

theorem left_empty (a : Lift) : seq empty a = a := by simp [seq, empty]
theorem right_empty (a : Lift) : seq a empty = a := by simp [seq, empty]

theorem rephase_left (a b : Lift) (d : Bool) :
    seq (rephase a d) b = rephase (seq a b) d := by
  cases d <;> simp [seq, rephase] <;> grind

/-- Same projective label iff a single input-independent sign relates the
two signed actions on *both* basis vectors. -/
theorem projective_iff (a b : Lift) :
    key a = key b ↔
    ∃ d : Bool, ∀ i : Bool, act a (i,false) = act b (i,d) := by
  rcases a with ⟨x,z,s⟩
  rcases b with ⟨u,v,t⟩
  cases x <;> cases z <;> cases s <;> cases u <;> cases v <;> cases t <;> decide

def omegaBit (a b : Lift) : Bool := (a.x && b.z) ^^ (a.z && b.x)

theorem interchange (a b : Lift) :
    seq a b = rephase (seq b a) (omegaBit a b) := by
  rcases a with ⟨x,z,s⟩
  rcases b with ⟨u,v,t⟩
  cases x <;> cases z <;> cases s <;> cases u <;> cases v <;> cases t <;> rfl

theorem lift_independent (a b : Lift) (p q : Bool) :
    omegaBit (rephase a p) (rephase b q) = omegaBit a b := rfl

theorem nonzero_distinct (a b : Lift) :
    omegaBit a b = true ↔ key a ≠ key empty ∧ key b ≠ key empty ∧ key a ≠ key b := by
  rcases a with ⟨x,z,s⟩
  rcases b with ⟨u,v,t⟩
  simp only [key, omegaBit, empty]
  cases x <;> cases z <;> cases u <;> cases v <;> decide

theorem central_iff (a : Lift) :
    (∀ b, seq a b = seq b a) ↔ key a = key empty := by
  constructor
  · intro h
    have p := h ⟨true,false,false⟩
    have q := h ⟨false,true,false⟩
    rcases a with ⟨x,z,s⟩
    cases x <;> cases z <;> cases s <;> simp [seq,key,empty] at *
  · intro h b
    rcases a with ⟨x,z,s⟩
    simp only [key, empty, Prod.mk.injEq] at h
    rw [h.1,h.2]
    simp [seq,Bool.xor_comm]

inductive Gate where
  | X | Z
  deriving DecidableEq, Repr

def step : Gate → Lift
  | .X => ⟨true,false,false⟩
  | .Z => ⟨false,true,false⟩

def word : List Gate → Lift
  | [] => empty
  | h :: t => seq (step h) (word t)

theorem word_append (u v : List Gate) : word (u ++ v) = seq (word u) (word v) := by
  induction u with
  | nil => simp [word, left_empty]
  | cons a u ih => simp [word, ih, seq_assoc]

/-- No common open prefix or suffix can reveal a discarded central sign. -/
theorem open_context (u v : List Gate) :
    (∀ p q, key (word (p ++ u ++ q)) = key (word (p ++ v ++ q))) ↔
    key (word u) = key (word v) := by
  constructor
  · intro h
    simpa using h [] []
  · intro h p q
    have hx := congrArg Prod.fst h
    have hz := congrArg Prod.snd h
    simp only [key] at hx hz
    simp only [word_append, seq, key, hx, hz]

theorem cancel (u : List Gate) : seq (word u) (word u.reverse) = empty := by
  induction u with
  | nil => rfl
  | cons g u ih =>
    rw [List.reverse_cons, word_append, word, seq_assoc, ← seq_assoc (word u), ih,
      left_empty, word, word, right_empty]
    cases g <;> rfl

theorem commutator (u v : List Gate) :
    word (u ++ v ++ u.reverse ++ v.reverse) =
      rephase empty (omegaBit (word u) (word v)) := by
  rw [word_append, word_append, word_append, interchange (word u) (word v),
      rephase_left, rephase_left, seq_assoc (word v), cancel, right_empty, cancel]

/-- Unnormalized control amplitudes after recombining the two routes.
The actual two output amplitudes have a common factor of 1/2. -/
def signAmp (s : Bool) : Int := if s then -1 else 1
def ports (s t : Bool) : Int × Int :=
  (signAmp s + signAmp t, signAmp s - signAmp t)

theorem interferometer (a b : Lift) :
    let p := ports (seq a b).s (seq b a).s
    key (seq a b) = key (seq b a) ∧
    (if omegaBit a b then p.1 = 0 ∧ p.2.natAbs = 2
     else p.1.natAbs = 2 ∧ p.2 = 0) := by
  rcases a with ⟨x,z,s⟩
  rcases b with ⟨u,v,t⟩
  cases x <;> cases z <;> cases s <;> cases u <;> cases v <;> cases t <;> decide

theorem negative_minimum :
    word [.X,.Z,.X,.Z] = rephase empty true ∧
    word [.X,.X,.Z,.Z] = empty ∧
    ∀ w, word w = rephase empty true → 4 ≤ w.length := by
  refine ⟨rfl, rfl, ?_⟩
  rintro (_|⟨a,_|⟨b,_|⟨c,_|⟨d,t⟩⟩⟩⟩)
  · decide
  · cases a <;> decide
  · cases a <;> cases b <;> decide
  · cases a <;> cases b <;> cases c <;> decide
  · simp

/-- Allow the fused X,Z operation as one primitive and two suffice. -/
theorem shorter_with_composites :
    seq (word [.X,.Z]) (word [.X,.Z]) = rephase empty true := by rfl

/-- If intermediate outputs can be tapped, the very first basis index
already distinguishes these two orders on the zero input. -/
theorem prefix_visible :
    (act (step .X) (false,false)).1 ≠ (act (step .Z) (false,false)).1 := by decide

/-- A different lift of the *label addition law*, not a phase-gauge
change of two given qubit matrices. It can act by signed translations
on a four-state basis indexed by Axis. -/
def flat (a b : Lift) : Lift :=
  ⟨a.x ^^ b.x, a.z ^^ b.z, a.s ^^ b.s⟩

def flatWord : List Gate → Lift
  | [] => empty
  | g :: w => flat (step g) (flatWord w)

theorem flat_commutes (a b : Lift) : flat a b = flat b a := by
  simp [flat,Bool.xor_comm]

theorem flat_assoc (a b c : Lift) : flat (flat a b) c = flat a (flat b c) := by
  simp only [flat,Bool.xor_assoc]

/-- No recording of coarse labels, even after *every* word, determines
the interference law in the absence of a chosen extension. -/
theorem coarse_blind :
    (∀ w, key (flatWord w) = key (word w)) ∧
    flatWord [.X,.Z,.X,.Z] = empty ∧ word [.X,.Z,.X,.Z] = rephase empty true := by
  refine ⟨?_,rfl,rfl⟩
  intro w
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [key,Prod.mk.injEq] at ih
    simp only [word,flatWord,flat,seq,key,ih.1,ih.2]

def elapsed (f : Gate → Nat) : List Gate → Nat
  | [] => 0
  | g :: w => f g + elapsed f w

theorem elapsed_append (f : Gate → Nat) (u v : List Gate) :
    elapsed f (u ++ v) = elapsed f u + elapsed f v := by
  induction u with
  | nil => simp [elapsed]
  | cons g u ih => simp [elapsed, ih, Nat.add_assoc]

theorem same_duration (f : Gate → Nat) (u v : List Gate) :
    elapsed f (u ++ v) = elapsed f (v ++ u) := by
  rw [elapsed_append, elapsed_append, Nat.add_comm]

theorem rescale (f : Gate → Nat) (k : Nat) (u : List Gate) :
    elapsed (fun g => k * f g) u = k * elapsed f u := by
  induction u with
  | nil => simp [elapsed]
  | cons g u ih => simp [elapsed, ih, Nat.mul_add]

end Chronology
