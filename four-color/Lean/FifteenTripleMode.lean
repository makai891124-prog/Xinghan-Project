import FifteenTripleFrame

/-!
三线切口的精确外部读法。用一次标准外线赋值和内部总点数，重建对其余外部输入的全部响应。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}

/-- The external response either vanishes, or has one charge and one signed exponent. -/
inductive Mode where
  | off
  | live (r j : P)
  deriving DecidableEq, Repr

open Mode

def pack (r : P) : Q → Mode
  | .dark => off
  | .exp y => live r y

def summary (s : List E) (f : List (Star E)) (v : Star E) (d : E → P) :=
  pack (charge s d) (part s (test f) d (seed v))

def amp : Mode → P → P → Q
  | off, _, _ => 0
  | live r j, x, h => exp (r*x + j*h)

def response (v : Star E) (m : Mode) (c : E → P) :=
  amp m (c v.1) (c v.2.1 + -c v.1) * test [v] c

theorem packed (r : P) (q : Q) (x : P) {h : P} (t : h ≠ .z) :
    exp (r*x) * twistValue h q = amp (pack r q) x h := by
  cases q with
  | dark =>
    cases h <;> simp [twistValue,pack,amp,show Q.dark = 0 from rfl]
  | exp j =>
    cases h with
    | z => exact (t rfl).elim
    | a => simp [pack,amp,twistValue,timesa,exp_add]
    | b => simp [pack,amp,twistValue,timesb,square_exp,exp_add]

theorem frame_response (a : (legs v).Nodup) (m : Mode) (x : P) {h : P} (t : h ≠ .z) :
    response v m (frame v x h) = amp m x h := by
  have q : Proper [v] (frame v x h) := by simpa [Proper] using realize a x h t
  have r : x+h + -x = h := by rw [addp x h,assocp,pn,zp]
  rw [response,test_ok _ _ q,mul1,(coordinates a x h).1,(coordinates a x h).2.1,r]

theorem formula (p : Patch s f v) (d : E → P) :
    part s (test f) d = response v (summary s f v d) := by
  funext u
  by_cases a : passes v u
  · obtain ⟨h,t,k⟩ := actual p.separate a
    rw [← p.same k,value p d _ t,packed _ _ _ t]
    have m₁ := k v.2.1 (by simp [legs])
    have eq : u v.2.1 + -u v.1 = h := by
      rw [← m₁,(coordinates p.separate _ _).2.1,addp (u v.1) h,assocp,pn,zp]
    have j : Proper [v] u := by simpa [Proper] using a
    rw [response,test_ok _ _ j,mul1,eq]
    rfl
  have j : ¬Proper [v] u := fun k => a (k v (by simp))
  rw [p.blocked a,response,test_bad _ _ j,mul0]

omit [DecidableEq E] in
theorem amp_eq (m r : Mode) (h : ∀ x, amp m x .a = amp r x .a) : m=r := by
  have u := h .z
  have w := h .a
  cases m <;> cases r <;> simp only [amp,timesz,timesa,pz] at u w
  · rfl
  · exact (exp_nz _ u.symm).elim
  · exact (exp_nz _ u).elim
  rename_i x i y j
  have b : i=j := Q.exp.inj u
  subst j
  have k := congrArg (fun w' => w' + -i) (Q.exp.inj w)
  simp only [assocp,pn,zp] at k
  rw [k]

end Xinghan.Marked.Triple
