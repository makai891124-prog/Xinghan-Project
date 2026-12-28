import FifteenFrameClean

/-!
把方向的一位藏在环的最后一问。沿圈异或把所有未知词位抵消，读回该方向位。同一个比较方向中的不同记录仍保留圈的全部距离。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

/-- The first block has distance two. The second has distance three. -/
def level (c : Bool) := if c then 3 else 2

def tag (c : Bool) (f : Face) := parity f && (c || decide (f.val%2=1))
def last (c : Bool) : Core := if c then 4 else 2

def second (n : Nat) (c : Bool) (j : Nat) : Edge n :=
  if h : 0<j ∧ j≤n then next ⟨j-1,by omega⟩ 8
  else central (if n<j then last c else 8)

def cross (n : Nat) (c : Bool) (q : Link) : Query n :=
  (pin n q.1,second n c q.2)

theorem last_eq (c : Bool) (f : Face) (v : Bool) :
    grid f (arm v) (last c) = ((parity f && v) ^^ tag c f) := by
  revert c f v;decide

theorem compare (c : Bool) (f : Face) (x : Word n) (q : Link) :
    read (f,x) (cross n c q)=
      ((parity f && ask x q) ^^ (tag c f && decide (n<q.2))) := by
  simp only [read,cross,pinned,ask,second]
  change grid f (arm (wire x q.1)) _=_
  split
  next h =>
    have r : old x (next ⟨q.2-1,by omega⟩ 8)=arm (x ⟨q.2-1,by omega⟩ ^^ true) :=
      reflect x ⟨q.2-1,by omega⟩ true
    rw [r,gate]
    have u : wire x q.2=x ⟨q.2-1,by omega⟩ := by simp [wire,h]
    simp [u,Nat.not_lt.mpr h.2]
  next h =>
    have u : wire x q.2=false := by simp [wire,h]
    rw [u]
    change grid f (arm _) (if n<q.2 then last c else 8)=_
    split
    next j => simp [j,last_eq]
    next j =>
      change grid f (arm _) (arm true)=_
      simp [j,gate]

def ringQ (n : Nat) (c : Bool) := (cycle n).map (cross n c)

theorem same_cycle (c : Bool) {f : Face} (h : parity f=true) (x y : Word n) (L : List Link) :
    dist (f,x) (f,y) (L.map (cross n c))=hits (diff x y) L := by
  induction L with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map,dist,ih,cost,compare,h,hits,two_links]
    cases ask x q <;> cases ask y q <;> cases tag c f <;> cases decide (n<q.2) <;> rfl

def pointValue (c : Bool) (s : State n) (i : Nat) :=
  (parity s.1 && wire s.2 i) ^^ (tag c s.1 && decide (n<i))

theorem edgeValue (c : Bool) (s : State n) (i : Nat) (l : i≤n) :
    read s (cross n c (i,i+1))=(pointValue c s i ^^ pointValue c s (i+1)) := by
  rcases s with ⟨f,w⟩
  simp only [compare,ask,pointValue,decide_eq_false (Nat.not_lt.mpr l)]
  cases parity f <;> simp

theorem interval (c : Bool) (x y : State n) (i k) (h : i+k≤n+1)
    (d : dist x y ((run i k).map (cross n c))=0)
    (f : pointValue c x i=pointValue c y i) : pointValue c x (i+k)=pointValue c y (i+k) := by
  induction k generalizing i with
  | zero => exact f
  | succ k ih =>
    simp only [run,List.map,dist,Nat.add_eq_zero_iff,cost_zero] at d
    have p := d.1
    rw [edgeValue _ _ _ (by omega),edgeValue _ _ _ (by omega),f] at p
    rw [show i+(k+1)=i+1+k by omega]
    exact ih _ (by omega) d.2 (by simpa using p)

theorem even_charge (c : Bool) (f g : Face) (w v : Word n) :
    cost (tag c f) (tag c g) ≤ dist (f,w) (g,v) (ringQ n c) := by
  by_cases d : dist (f,w) (g,v) (ringQ n c)=0
  · have s := interval c (f,w) (g,v) 0 (n+1) (by omega) d
      (by simp [pointValue,wire_zero])
    have p : tag c f=tag c g := by simpa [pointValue,wire,show ¬n+1≤n by omega] using s
    simp [p,cost]
  have g₁ := cost_le (tag c f) (tag c g)
  omega

end Xinghan.Marked.Contact.Span.Echo.Compass
