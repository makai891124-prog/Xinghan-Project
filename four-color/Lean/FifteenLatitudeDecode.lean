import FifteenLatitudeSolution

/-!
一行方向表的全部信息可以从首圈的两个读数与改动路线重放。给出合法视角表的反推，允许北极和南极以外任意多圈。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

variable {h : 2≤n} {p q : Site n k → Bool}

def readRow (q : Site n k → Bool) (r : Fin k) (i : Fin n) := q (.ring r i)
def data (c : Nat → Fin n) (q : Site n k → Bool) (r : Fin k) :=
  extract (c r.val) (readRow q r)

theorem row_ok (m : Safe h (changed c) q) (r : Fin k) :
    stripe r.val (c r.val) (readRow q r) := fun i e => m _ _ (.rim r i) e

theorem neighbor_ok (m : Safe h (changed c) q) {d : Nat} (z : d+1<k) :
    Interlock d (c d) (c (d+1)) (readRow q ⟨d,by omega⟩) (readRow q ⟨d+1,z⟩) :=
  fun _ _ e => m _ _ (.across (r:=⟨d,by omega⟩) (t:=⟨d+1,z⟩) rfl e)

theorem trail (m : Safe h (changed c) q) : Path c k :=
  fun d z => must (neighbor_ok m z) (row_ok m ⟨d+1,z⟩)

theorem memory (o : n%2=1) (m : Safe h (changed c) q) (s : 0<k) (r : Fin k) :
    data c q r = spin c (data c q ⟨0,s⟩) r.val := by
  obtain ⟨l,t⟩ := r
  induction l with
  | zero => rfl
  | succ i ih =>
    have eq := ((enough h o (row_ok m ⟨i,by omega⟩) (row_ok m ⟨i+1,t⟩)).mp (neighbor_ok m t)).2
    change data c q ⟨i+1,t⟩ = advance _ _ (data c q ⟨i,by omega⟩) at eq
    rw [eq,ih]
    rfl

theorem decoded (o : n%2=1) (m : Safe h (changed c) q) (s : 0<k) :
    compiled c (data c q ⟨0,s⟩) = q := by
  funext a
  cases a with
  | north =>
    have z := m _ _ (.top (k:=k) (r:=⟨0,s⟩) rfl (c 0)) (by simp [changed,base,odd])
    exact Meeting.agree_bool different_bit z.symm
  | south =>
    let r : Fin k := ⟨k-1,by omega⟩
    have t : r.val+1=k := by simp only [r]; omega
    have z := m _ _ (.bottom t (c r.val)) (by simp [changed,base,← t,plus_one])
    change (!(spin c (data c q ⟨0,s⟩) r.val).1) = _
    rw [← memory o m s r]
    exact Meeting.agree_bool different_bit z.symm
  | ring r i =>
    rw [compiled,← memory o m s r,data,recorded h (row_ok m r)]
    rfl

theorem possible (h : 2≤n) (o : n%2=1) (k : Nat) (c : Nat → Fin n) :
    (∃ A, Meeting.Actual (net h k) (Meeting.sides (changed c)) A) ↔ Path c k := by
  constructor
  · rintro ⟨A,t⟩
    obtain ⟨p,q,hq,rfl⟩ := Meeting.recover (covers h k) t
    exact trail (safe_iff.mpr hq.2)
  exact fun z => ⟨_,atlas h o z (false,false)⟩

end Xinghan.Marked.Latitude
