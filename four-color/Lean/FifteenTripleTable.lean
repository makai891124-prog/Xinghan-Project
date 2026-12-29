import FifteenTripleSecond

/-!
留下一到两份确实存在的同价选择。若第二问在最低费用上没有另一相位，就证明所有最低费用的活点表同相。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}

open Mode Branch

variable {w : Row E → Q} {x y : Card E}

/-- Return the same ticket twice if the best cost admits just one phase. -/
def second (v : Star E) (xs : List (Card E)) (x : Card E) :=
  match pick xs (ask v (normal v x.row)) with
  | none => x
  | some y => if y.cost=x.cost then y else x

def report (v : Star E) (xs : List (Card E)) :=
  (pick xs (normal v)).map fun x => (x,second v xs x)

def phase (v : Star E) (x : Card E) := Xinghan.Marked.unpack (normal v x.row)

structure Complete (s : List E) (f : List (Star E)) (v : Star E) (x y : Card E) : Prop where
  least : Least s f v x.cost
  one : Ticket s f v x.cost x
  two : Ticket s f v x.cost y
  all : phase v y=phase v x → ∀ i, At s f v x.cost i → i = phase v x

theorem same_phase (a : Ticket s f v x.cost x)
    (k : ∀ d, mass s d=x.cost → sample s f v d ≠ 0 → sample s f v d ≠ normal v x.row → False)
    (i : P) (t : At s f v x.cost i) : i=phase v x := by
  obtain ⟨d,u,w⟩ := t
  by_cases q : sample s f v d=normal v x.row
  · exact Q.exp.inj (w.symm.trans (q.trans (exp_unpack a.alive).symm))
  exact (k _ u (fun h => exp_nz i (w.symm.trans h)) q).elim

theorem compact (h : Patch s f v) (a : Best s f (normal v) x) :
    Complete s f v x (second v (poolOpen f v) x) := by
  have l := first_min a
  have t := prime_ticket a
  unfold second
  cases eq : pick (poolOpen f v) (ask v (normal v x.row)) with
  | none =>
    refine ⟨l,t,t,fun _ => same_phase t ?_⟩
    intro d _ w q
    exact (asks_for ..).mpr ⟨w,q⟩ (absent h (ask_linear v _) eq d)
  | some y =>
    obtain ⟨price,auth,alive,min⟩ := picked h (ask_linear v _) eq
    rw [auth,asks_for] at alive
    change Complete s f v x (if y.cost=x.cost then y else x)
    split
    next e =>
      have ok : normal v y.row=sample s f v y.tag := by rw [auth]; rfl
      have k : Ticket s f v x.cost y :=
        ⟨price.symm.trans e,ok,fun j => alive.1 (ok.symm.trans j)⟩
      refine ⟨l,t,k,?_⟩
      intro matched
      exfalso
      apply alive.2
      exact k.of_phase.trans ((congrArg exp matched).trans (exp_unpack t.alive))
    next e =>
      refine ⟨l,t,t,fun _ => same_phase t ?_⟩
      intro d m w q
      have v₁ := min d ((asks_for ..).mpr ⟨w,q⟩)
      have v₂ := l.lower _ alive.1
      omega

theorem report_spec (h : Patch s f v) :
    match report v (poolOpen f v) with
    | none => ∀ d, sample s f v d=0
    | some (x,y) => Complete s f v x y := by
  unfold report
  cases u : pick (poolOpen f v) (normal v) with
  | none => exact absent h (normal_linear v) u
  | some x => exact compact h (picked h (normal_linear v) u)

end Xinghan.Marked.Triple
