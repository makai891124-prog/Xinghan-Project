import FifteenSectorMachine

/-!
奇数要求的总数与度数相合。两点同处一个球面给出内积项，分处指定的两个球面给出交叉项。
-/
namespace Xinghan.Marked.Sector

/-- Count the number of odd requests; for an undotted block the
    parity is one plus the half-Euler change. -/
def Jump (x : Block) := ((x.u:Int)-x.v)/2

def demand : List Block → Nat
  | [] => 0
  | x::l => x.request+demand l

def shift : List Block → Int
  | [] => 0
  | x::l => Jump x + shift l

theorem difference_parity (x : Block) (e : (x.u+x.v)%2=0) :
    (x.request:Int)%2 = (1+Jump x)%2 := by
  unfold Jump Block.request;omega

theorem demand_parity (l : List Block) (e : ∀ x ∈ l, (x.u+x.v)%2=0) :
    (demand l:Int)%2 = ((l.length:Int)+shift l)%2 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have r := ih (fun y p => e y (by simp [p]))
    have := difference_parity x (e x (by simp))
    simp only [demand,shift,List.length_cons];omega

theorem grade_parity (l : List Block) (e : ∀ x ∈ l, (x.u+x.v)%2=0)
    {D u v k : Int} (s : D=k+u+v) (b : shift l=v-u) :
    (demand l:Int)%2=(D+((l.length:Int)-k))%2 := by
  rw [demand_parity l e,b];omega

/- The two-dot rule in component coordinates. None means the edge is thin. -/
variable {ι : Type} [DecidableEq ι]

def seen (i : Option ι) : Mask ι :=
  fun j => decide (i=some j)
def two (x y : Option ι) (p : Mask ι) :=
  x≠none ∧ y≠none ∧ plus (seen x) (seen y)=p

theorem gram (x y : Option ι) : two x y zero ↔ ∃ i, x=some i ∧ y=some i := by
  cases x with
  | none => simp [two]
  | some i =>
    cases y with
    | none => simp [two]
    | some j =>
      constructor
      · rintro ⟨_,_,e⟩
        have h := congrFun e i
        simp [plus,seen,zero] at h
        exact ⟨i,rfl,by simp [h]⟩
      rintro ⟨k,b,r⟩
      refine ⟨by simp,by simp,?_⟩
      rw [r,b]; funext a; simp [plus,zero]


theorem cross {i j : ι} (n : i≠j) (x y : Option ι) :
    two x y (plus (seen (some i)) (seen (some j))) ↔
    (x=some i ∧ y=some j) ∨ (x=some j ∧ y=some i) := by
  constructor
  · rintro ⟨_,_,v⟩
    have a := congrFun v i
    have b := congrFun v j
    simp only [seen,plus] at a b
    by_cases p : x=some i
    · left;constructor
      · exact p
      simp [p,n] at b; exact b
    have e : y=some i := by simpa [p,Ne.symm n] using a
    right; exact ⟨by simpa [e,n] using b,e⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨by simp,by simp,rfl⟩
  refine ⟨by simp,by simp,?_⟩
  funext t;exact Bool.xor_comm _ _

theorem too_many {p : Mask ι} (i j k : ι) (a : i≠j) (b : j≠k) (c : i≠k)
    (u : p i=true) (v : p j=true) (w : p k=true) (x y : Option ι) :
    ¬two x y p := by
  rintro ⟨_,_,e⟩
  have hit (d) (h : p d=true) : x=some d ∨ y=some d := by
    have r := congrFun e d
    by_cases l : x=some d
    · exact .inl l
    exact .inr (by simpa [plus,seen,h,l] using r)
  have := hit i u
  have := hit j v
  have := hit k w
  grind

end Xinghan.Marked.Sector
