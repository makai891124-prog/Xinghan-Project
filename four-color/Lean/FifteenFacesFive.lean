import FifteenFacesExtend

/-!
不论是保证至少一次亮还是恢复全部单点读数，恰好五次足够。下界从整体翻转之外的五个自由位推出。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}
variable {l : List Border} {e : Border} {v w : Face}

def bit (n : Nat) := decide (n%2=1)
def card (n : Nat) : Record := ⟨bit n, bit (n/2),bit (n/4),bit (n/8),bit (n/16)⟩
def address (r : Record) :=
  r.mate.toNat+2*r.front.toNat+4*r.back.toNat+8*r.near.toNat+16*r.far.toNat

theorem expand (n : Nat) : (bit n).toNat=n%2 := by
  by_cases e : n%2=1
  · simp [bit,e]
  have i : n%2=0 := by omega
  simp [bit,i]

theorem reverse (h : n<32) : address (card n)=n := by
  simp only [address,card,expand]
  omega

def log (F : Paint) : List Border → Nat
  | [] => 0
  | e::l => (e.read F).toNat + 2*log F l

theorem length (l : List Border) (F : Paint) : log F l < 2^l.length := by
  induction l with
  | nil => simp [log]
  | cons e l ih =>
    rw [log,List.length_cons,Nat.pow_succ]
    have d := (e.read F).toNat_lt
    omega

theorem aligned (h : log F l=log G l) : ∀ e∈l,e.read F=e.read G := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [log,log] at h
    have d : e.read F=e.read G ∧ log F l=log G l := by
      revert h
      cases e.read F <;> cases e.read G <;> simp <;> omega
    intro a m
    rcases List.mem_cons.mp m with rfl|k
    · exact d.1
    exact ih d.2 _ k

theorem five (h : Connected l) : 5≤l.length := by
  have p : 32≤2^l.length := by
    apply Recall.cardinal (fun n => log (attach (card n)) l) (fun _ _ => length ..)
    intro i u j v e
    obtain ⟨z,f⟩ := difference h (aligned e)
    have y : false=(false ^^ z) := f (.z,false)
    rw [Bool.false_xor] at y
    have eq : attach (card j)=attach (card i) := by
      funext x; rw [f,← y,Bool.xor_false]
    have t : card j=card i := congrArg file eq
    exact (reverse u).symm.trans ((congrArg address t.symm).trans (reverse v))
  apply Classical.byContradiction
  intro a
  have f := Nat.pow_le_pow_right (by decide : 0<2) (show l.length≤4 by omega)
  omega

def basis : List Border := [rim 1,rim 2,rim 3,rim 7,rim 11]

theorem spanning : Connected basis := by
  have star (v : Face) : Reach basis (.z,false) v := by
    have a : Reach basis (.z,false) (.a,false) := .back (.step (rim 1) (by simp [basis]))
    rcases v with ⟨i,t⟩
    cases i <;> cases t
    · exact .stay _
    · exact .append a (.step (rim 3) (by simp [basis]))
    · exact a
    · exact .back (.step (rim 11) (by simp [basis]))
    · exact .step (rim 2) (by simp [basis])
    exact .step (rim 7) (by simp [basis])
  exact fun v w => .append (.back (star v)) (star w)

theorem minimal : Detects basis ∧ Determines basis ∧ basis.length=5 ∧
    (∀ l,Detects l ∨ Determines l → 5≤l.length) :=
  ⟨exact_hit.mpr spanning,exact_see.mpr spanning,rfl,fun _ h =>
    five (h.elim exact_hit.mp exact_see.mp)⟩

end Xinghan.Marked.Listen.Hear.Faces
