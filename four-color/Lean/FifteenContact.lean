import FifteenLastDot

/-!
三边与两边接合时，一侧究竟需交出多少资料？
读数的下标是允许点数减实际点数，可为负数。
short 的来源是负次数的闭泡沫多项式必须为零，
只在差为正的三倍数时才能直接读作固定三岔口后的迹。
-/

namespace Xinghan.Marked.Contact

open Q

def Signal := Int → Q → Prop

structure Law (R : Signal) : Prop where
  place : ∀ k u₀, R k u₀ → ∀ p : P, R (k-1) (exp p * u₀)
  short : ∀ k u₀, R k u₀ → 0 < k → k % 3 = 0 → echo u₀ = 0

variable {R S T : Signal} {k j : Int} {u₀ v₀ : P}

/-- The exponent records one nonzero field amplitude. -/
def Can (R : Signal) (k : Int) (p : P) : Prop := R k (exp p)

def Avoid (R : Signal) (k : Int) (p : P) : Prop := ∃ q, Can R k q ∧ q ≠ p

theorem below (h : Law R) (x : Can R k u₀) (lt : j < k) (v₀ : P) : Can R j v₀ := by
  have step {i : Int} {u : P} (y : Can R i u) (w : P) : Can R (i-1) w := by
    have t := h.place _ _ y (w + -u)
    change R _ (exp (w + -u + u)) at t
    rw [assocp,np,zp] at t
    exact t
  suffices ∀ n : Nat, Can R (k-1-n) v₀ by
    have e : k-1-↑(k-1-j).toNat = j := by omega
    rw [← e]
    exact this _
  intro n
  induction n with
  | zero => simpa using step x v₀
  | succ n ih =>
    rw [show k-1-↑(n+1) = k-1-n-1 by omega]
    exact step ih v₀

theorem lower (h : Law R) (x : Can R k u₀) (lt : j < k) (v₀ : P) : Avoid R j v₀ := by
  refine ⟨.a + v₀,below h x lt _,?_⟩
  cases v₀ <;> decide

theorem floorTest (h : Law R) (x : Can R 3 u₀) : u₀ = .z := by
  have eq := h.short _ _ x (by decide) (by decide)
  revert eq
  cases u₀ <;> decide

theorem ceiling (h : Law R) (x : Can R k u₀) : k ≤ 3 := by
  apply Classical.byContradiction
  intro gt
  have y := below h x (show (3 : Int) < k by omega) .a
  have := floorTest h y
  contradiction

theorem edgeCeiling (h : Law R) (x : Avoid R k .z) : k ≤ 2 := by
  obtain ⟨p,y,off⟩ := x
  have := ceiling h y
  by_cases e : k = 3
  · exact (off (floorTest h (e ▸ y))).elim
  omega

theorem face_trace (x y : Q) : echo (x * (y*y)) = 1 ↔
    ∃ u₀ v₀, x = exp u₀ ∧ y = exp v₀ ∧ u₀ ≠ v₀ := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> simp <;> decide

theorem wire_trace (x : Q) : echo x = 1 ↔ ∃ u₀, x = exp u₀ ∧ u₀ ≠ .z := by
  rcases x with _|(_|_|_) <;> simp <;> decide

def Vertex (R S : Signal) : Prop :=
  ∃ k u₀ v₀, Can R k u₀ ∧ Can S (3-k) v₀ ∧ u₀ ≠ v₀

def Edge (R S : Signal) : Prop :=
  ∃ k, Avoid R k .z ∧ Avoid S (2-k) .z

theorem vertex_iff : Vertex R S ↔
    ∃ k x y, R k x ∧ S (3-k) y ∧ echo (x * (y*y)) = 1 := by
  constructor
  · rintro ⟨k,u₀,v₀,x,y,e⟩
    exact ⟨k,_,_,x,y,(face_trace _ _).mpr ⟨_,_,rfl,rfl,e⟩⟩
  rintro ⟨k,x,y,u,v,p⟩
  obtain ⟨u₀,v₀,rfl,rfl,e⟩ := (face_trace _ _).mp p
  exact ⟨k,u₀,v₀,u,v,e⟩

theorem edge_iff : Edge R S ↔
    ∃ k x y, R k x ∧ S (2-k) y ∧ echo x * echo y = 1 := by
  have both (x y : Q) : echo x * echo y = 1 ↔ echo x = 1 ∧ echo y = 1 := by
    rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> decide
  constructor
  · rintro ⟨k,⟨u₀,x,h⟩,⟨v₀,y,t⟩⟩
    exact ⟨k,_,_,x,y,(both _ _).mpr
      ⟨(wire_trace _).mpr ⟨_,rfl,h⟩,(wire_trace _).mpr ⟨_,rfl,t⟩⟩⟩
  rintro ⟨k,x,y,u,v,p⟩
  obtain ⟨l,r⟩ := (both _ _).mp p
  obtain ⟨u₀,rfl,i⟩ := (wire_trace _).mp l
  obtain ⟨v₀,rfl,j⟩ := (wire_trace _).mp r
  exact ⟨k,⟨u₀,u,i⟩,⟨v₀,v,j⟩⟩

theorem vertex_flip (R S : Signal) : Vertex R S ↔ Vertex S R := by
  suffices ∀ X Y : Signal, Vertex X Y → Vertex Y X from ⟨this R S,this S R⟩
  rintro X Y ⟨k,u₀,v₀,x,y,e⟩
  exact ⟨3-k,v₀,u₀,y,by rw [show (3:Int)-(3-k)=k by omega]; exact x,Ne.symm e⟩

variable {n : Nat}

def data (D : Int) (l : Cloud n) (allow : (Points n → Q) → Prop) : Signal :=
  fun k x => ∃ t : List (Points n → Q), (t.length : Int)+k=D ∧
    (∀ f ∈ t, allow f) ∧ sense l (readDots t) = x

theorem of_cloud (D : Int) (l : Cloud n) {allow : (Points n → Q) → Prop}
    (stars : ∀ p, allow (fun _ => exp p))
    (neg : ∀ k x, data D l allow k x → 0 < k → k % 3 = 0 → echo x = 0) :
    Law (data D l allow) := by
  refine ⟨?_,neg⟩
  rintro k x ⟨t,sz,real,rfl⟩ p
  refine ⟨(fun _ => exp p)::t,by rw [List.length_cons]; omega,?_,?_⟩
  · intro f m
    rcases List.mem_cons.mp m with rfl|m
    · exact stars _
    exact real _ m
  change sense l (fun y => exp p * readDots t y) = _
  exact sense_scale _ _ _

end Xinghan.Marked.Contact
