import FifteenContactMin

/-!
只给“一次接合后能否得到 1”的是非回答。图块的内部操作保持固定。
本文件把按区域换标架后的三个单边问题，写成三边问题的特例。
-/

namespace Xinghan.Marked.Contact

open Kind

def ask (c d : Kind) : Bool :=
  let m := level c + level d
  decide (3 < m) || (decide (m=3) &&
    match pinned c, pinned d with
    | some x, some y => decide (x ≠ y)
    | _, _ => true)

theorem ask_works (c d : Kind) : ask c d = true ↔ works c d := by
  have r (x y : Option P) : (match x,y with
      | some i, some j => decide (i ≠ j)
      | _, _ => true) = true ↔ separate x y := by
    cases x with
    | none => simp [separate]
    | some u =>
      cases y with
      | none => simp [separate]
      | some v =>
        simp only [decide_eq_true_eq]
        constructor
        · intro e p
          by_cases q : u=p
          · exact Or.inr fun f => e (q.trans (Option.some.inj f).symm)
          exact Or.inl fun f => q (Option.some.inj f)
        intro h eq
        subst v
        exact (h u).elim (fun f => f rfl) (fun f => f rfl)
  simp only [ask,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,r,works]

theorem ask_ok {R S : Signal} (h : Law R) (s : Law S) :
    ask (kind R) (kind S) = true ↔ Vertex R S :=
  (ask_works _ _).trans (vertex_sum h s).symm

/-- Moving the first port: the new exponent at level k is shifted by k times i. -/
def move (i : P) : Kind → Kind
  | .one v => .one (v.map fun p => p+i)
  | .two v => .two (v.map fun p => p+ -i)
  | t => t

def sameTurn (i : P) (R S : Signal) :=
  (Can R 3 .z ↔ Can S 3 .z) ∧
  (∀ p, Avoid S 2 p ↔ Avoid R 2 (p+i)) ∧
  (∀ p, Avoid S 1 p ↔ Avoid R 1 (p+ -i)) ∧
  (Avoid S 0 .z ↔ Avoid R 0 .z)

theorem slide (i p : P) (c : Option P) :
    varies (c.map fun u => u+i) p = varies c (p+ -i) := by
  cases c with
  | none => simp [varies]
  | some v =>
    apply propext
    rw [varies,varies,Option.map_some]
    apply not_congr
    simp only [Option.some.injEq]
    constructor
    · intro e
      rw [← e,assocp,pn,zp]
    intro e
    rw [e,assocp,np,zp]

def changed (i : P) (v : View) : View :=
  ⟨v.high,fun p => v.second (p+i),fun p => v.first (p+ -i),v.base⟩

theorem turn (i : P) (c : Kind) : changed i (behavior c) = behavior (move i c) := by
  cases c <;> simp only [changed,behavior,move]
  · rename_i l
    rw [show varies (l.map fun p => p+i) = (fun p => varies l (p+ -i)) from
      funext fun p => slide i p l]
  · rename_i l
    rw [show varies (l.map fun p => p+ -i) = (fun p => varies l (p+i)) from
      funext fun p => by rw [slide,nn]]

theorem moved {i : P} {R S : Signal} (h : Law R) (s : sameTurn i R S) :
    kind S = move i (kind R) := by
  have w : view S = changed i (view R) := by
    unfold view changed
    rw [propext s.1.symm,show Avoid S 2 = _ from funext fun p => propext (s.2.1 p),
      show Avoid S 1 = _ from funext fun p => propext (s.2.2.1 p),propext s.2.2.2]
  rw [kind,w,total h,turn,unique]

def wireQuestion (i : P) (d : Kind) : Kind :=
  if width d = 2 then .three else if width d = 1 then .two (some (-i))
  else if width d = 0 then .one (some i) else .silent

theorem mix_probe (f : P → Prop) (q : P) : mix f (varies (some q)) ↔ f q := by
  constructor
  · intro h
    exact (h.2.2 q).resolve_right (fun e => e rfl)
  intro h
  refine ⟨⟨q,h⟩,real_line _,?_⟩
  intro p
  by_cases eq : p = q
  · exact .inl (eq ▸ h)
  exact .inr fun e => eq (Option.some.inj e).symm

theorem prompt_zero (c : Kind) : ask c .zero = true ↔ (behavior c).high := by
  rw [ask_works,← rule]
  simp [fit,behavior,mix]

theorem prompt_one (c : Kind) (q : P) :
    ask c (.one (some q)) = true ↔ (behavior c).second q := by
  rw [ask_works,← rule]
  have no (f : P → Prop) : ¬ mix f (fun _ => False) := fun h => h.2.1.elim fun _ g => g
  simp only [fit,behavior,no,mix_probe,and_false,false_or,and_true]
  cases c <;> simp

theorem prompt_two (c : Kind) (q : P) :
    ask c (.two (some q)) = true ↔ (behavior c).first q := by
  rw [ask_works,← rule]
  simp only [fit,behavior,mix_probe,and_false,false_or,and_true]
  cases c <;> simp [mix]

theorem prompt_three (c : Kind) : ask c .three = true ↔ (behavior c).base := by
  rw [ask_works,← rule]
  cases c <;> simp [fit,mix,behavior]

theorem ask_off (c : Kind) : ask c .silent = false := by
  cases c <;> rfl

theorem wire_is_question (i : P) (d c : Kind) :
    ask c (wireQuestion i d) = true ↔ 2 ≤ width (move i c) + width d := by
  obtain ⟨_,lim,base,first,second⟩ := sizes (move i c)
  rw [← turn] at base first second
  have w := sizes d
  have e : width d = -1 ∨ width d = 0 ∨ width d = 1 ∨ width d = 2 := by omega
  rcases e with h|h|h|h
  · simp [wireQuestion,h,ask_off]
    omega
  · simp only [wireQuestion,h]
    change ask c (.one (some i)) = true ↔ _
    rw [prompt_one,Int.add_zero]
    simpa [changed] using second
  · simp only [wireQuestion,h]
    change ask c (.two (some (-i))) = true ↔ _
    rw [prompt_two,show 2 ≤ width (move i c) + 1 ↔ 1 ≤ width (move i c) by omega]
    simpa [changed] using first
  simp only [wireQuestion,h]
  change ask c .three = true ↔ _
  rw [prompt_three,show 2 ≤ width (move i c) + 2 ↔ 0 ≤ width (move i c) by omega]
  exact base

def phaseOf (j : Int) : P := if j%3 = 0 then .z else if j%3 = 1 then .a else .b

/-- Moving the anchor by i uses the same normalized records, rotated by k*i. -/
def twisted (i : P) (R S : Signal) :=
  ∀ k p, Can S k p ↔ Can R k (p + -(phaseOf k * i))

theorem same_turn {R S : Signal} {i : P} (h : twisted i R S) : sameTurn i R S := by
  have y (j : Int) (p : P) : Avoid S j p ↔ Avoid R j (p + -(phaseOf j * i)) := by
    let u := -(phaseOf j * i)
    constructor
    · rintro ⟨q,v,t⟩
      refine ⟨_,(h _ _).mp v,?_⟩
      change q+u ≠ p+u
      intro e
      have f := congrArg (fun x => x + -u) e
      simp only [assocp,pn,zp] at f
      exact t f
    rintro ⟨q,v,t⟩
    change q ≠ p+u at t
    refine ⟨q + -u,(h _ _).mpr ?_,?_⟩
    · change Can R j (q + -u + u)
      rw [assocp,np,zp]
      exact v
    intro e
    have f := congrArg (fun x => x+u) e
    simp only [assocp,np,zp] at f
    exact t f
  exact ⟨by simpa [phaseOf] using (h 3 .z).symm,
         fun p => by simpa [phaseOf] using y 2 p,
         fun p => by simpa [phaseOf] using y 1 p,
         by simpa [phaseOf] using y 0 .z⟩

def triple (c : Kind) :=
  (width (move .z c),width (move .a c),width (move .b c))

theorem hidden :
    triple (.two none) = triple .three ∧
    ask (.two none) .zero = false ∧ ask .three .zero = true := by decide

end Xinghan.Marked.Contact
