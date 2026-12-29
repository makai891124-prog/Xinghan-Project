import FifteenCensusTrim

/-!
去掉姓名后只记全灭到各层的人次。以 1 到 31 号六面标号为输入，实际下标为 0 到 30。模数 0 代表保留整个自然数，模数 2 只保留奇偶。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {X Y : Crowd} {p q : Nat → Bool}

def faceAt (i : Nat) := attach (card (i+1))
def dark (l : List Border) (i : Nat) := l.all fun e => !(e.read (faceAt i))

theorem dark_iff : dark l i=true ↔ Silent (faceAt i) l := by simp [dark,Silent]

theorem actual (u : i<31) : ∃ x : State,x.total=.b ∧ picture x=faceAt i := by
  have a : card (i+1)≠Faces.zero := by
    intro t
    have y := Faces.reverse (by omega : i+1<32)
    rw [t,show Faces.address Faces.zero=0 by rfl] at y
    omega
  obtain ⟨x,k,w⟩ := (Faces.onto _).mpr a
  exact ⟨x,k,(spelled _).symm.trans (congrArg attach w)⟩

theorem distinct (u : i<31) (v : j<31) (a : faceAt i=faceAt j) : i=j := by
  have h := congrArg (fun F => Faces.address (file F)) a
  simp only [faceAt,code,Faces.reverse (by omega : i+1<32),Faces.reverse (by omega : j+1<32)] at h
  omega

theorem reached (x : State) (u : x.total=.b) : ∃ i<31,picture x=faceAt i := by
  have a := (Faces.onto (Faces.read x)).mp ⟨x,u,rfl⟩
  have h (v : Record) (b : v≠Faces.zero) : ∃ i<31,v=card (i+1) := by
    obtain ⟨m,t,w,r,s⟩ := v
    let y := Faces.address ⟨m,t,w,r,s⟩
    have bm := m.toNat_lt
    have bt := t.toNat_lt
    have bw := w.toNat_lt
    have br := r.toNat_lt
    have bs := s.toNat_lt
    have z : 0<y := by
      apply Classical.byContradiction
      intro k
      apply b
      dsimp only [y,Faces.address] at k
      have nil (b : Bool) (a : b.toNat=0) : b=false := by cases b <;> first | rfl | contradiction
      rw [nil m (by omega),nil t (by omega),nil w (by omega),nil r (by omega),nil s (by omega)]
      rfl
    refine ⟨y-1,by dsimp only [y,Faces.address];omega,?_⟩
    rw [Nat.sub_add_cancel z]
    have eq (u v : Bool) (h : u.toNat=v.toNat) : u=v := by
      cases u <;> cases v <;> first | rfl | contradiction
    simp only [card,Record.mk.injEq,y,Faces.address]
    refine ⟨eq _ _ ?_,eq _ _ ?_,eq _ _ ?_,eq _ _ ?_,eq _ _ ?_⟩ <;> rw [Faces.expand] <;> omega
  obtain ⟨j,v,d⟩ := h _ a
  exact ⟨j,v,(spelled _).symm.trans (congrArg attach d)⟩

def tally (X : Crowd) (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => tally X p n + if p n then X n else 0

def left (X : Crowd) (l : List Border) := tally X (dark l) 31
def Agree (d : Nat) (P : List (List Border)) (X Y : Crowd) :=
  left X []%d=left Y []%d ∧ ∀ L∈P,∀ n,left X (L.take n)%d=left Y (L.take n)%d

def Reads (d : Nat) (P : List (List Border)) :=
  ∀ X Y,Agree d P X Y → ∀ i<31,X i%d=Y i%d

theorem same_tally (h : ∀ i<n,p i=q i) (X : Crowd) :
    tally X p n=tally X q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,ih (fun i u => h _ (by omega)),h n (by omega)]

theorem cover (u : ∀ i<n,X i<b) : tally X p n≤n*b := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have s := ih (fun i a => u _ (by omega))
    have t := u n (by omega)
    rw [tally,Nat.succ_mul]
    split <;> omega

theorem empty_at_five (h : Prior.Full l.reverse) (u : 5≤n) (k : 5≤l.length) (X : Crowd) :
    left X (l.take n)=0 := by
  have r := Prior.dimension h
  rw [List.length_reverse] at r
  rw [List.take_of_length_le (by omega : l.length≤n)]
  have m (i : Nat) (a : i<31) : dark l i=false := by
    apply Bool.eq_false_iff.mpr
    intro f
    obtain ⟨x,t,g⟩ := actual a
    have j : ¬Constant (faceAt i) := (detected _).mp ⟨x,by rw [← g]; exact displays t⟩
    exact j (quiet_end h (by omega) (dark_iff.mp f))
  have z (b : Nat) : tally X (fun _ => false) b=0 := by
    induction b with
    | zero => rfl
    | succ b ih => simp [tally,ih]
  exact (same_tally m X).trans (z _)

end Xinghan.Marked.Listen.Hear.Census
