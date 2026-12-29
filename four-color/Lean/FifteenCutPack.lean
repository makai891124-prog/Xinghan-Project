import FifteenCutDomain

/-!
偏移只可能为负二到正二，或者无起点可达。把偏移与可走起点放入 0 到 15，同一份摘要适用于任意上下文。
-/
namespace Xinghan.Marked.Cut

open Wheel

theorem dom_eq {u v : Strip} (h : dom u=dom v) {i : Nat} (a : i≤2) :
    alive u i=alive v i := by
  have u0 := bound u 0
  have u1 := bound u 1
  have u2 := bound u 2
  have v0 := bound v 0
  have v1 := bound v 1
  have v2 := bound v 2
  unfold dom at h
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega

theorem nonempty {u : Strip} {i} (a : i≤2) (b : alive u i≠0) : dom u≠0 := by
  unfold dom
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega

theorem masked {u v : Strip} (m : dom u=dom v) (a : dom u≠0 → shift u=shift v) :
    same u v := fun _ l => by_domain (dom_eq m l) (fun z => a (nonempty l z))

def good (k : Int) (m : Nat) := m=0 ∨
  (k= -2 ∧ m=4) ∨
  (k= -1 ∧ (m=2 ∨ m=4 ∨ m=6)) ∨
  (k=0 ∧ 1≤m ∧ m≤7) ∨
  (k=1 ∧ 1≤m ∧ m≤3) ∨
  (k=2 ∧ m=1)

theorem shapes (w : Strip) : good (shift w) (dom w) := by
  have a := moves w (i:=0) (by decide)
  have b := moves w (i:=1) (by decide)
  have c := moves w (i:=2) (by decide)
  have a' := bound w 0
  have b' := bound w 1
  have c' := bound w 2
  unfold good dom
  by_cases h : shift w=0
  · omega
  rcases (show shift w≤ -2 ∨ shift w= -1 ∨ shift w=1 ∨ 2≤shift w by omega)
    with k|k|k|k <;> omega

def pack (k : Int) (m : Nat) :=
  if m=0 then 0 else if k< -1 then 1 else if k= -1 then 1+m/2
  else if k=0 then 4+m else if k=1 then 11+m else 15

def key (w : Strip) := pack (shift w) (dom w)

theorem fits_four (w : Strip) : key w<16 := by
  have h := shapes w
  unfold good at h
  unfold key pack
  split <;> first | omega | skip
  split <;> first | omega | skip
  split <;> first | omega | skip
  split <;> first | omega | skip
  split <;> omega

def decode (b : Nat) : Nat × Int :=
  if b=0 then (0,0)
  else if b=1 then (4,-2)
  else if b≤4 then (2*(b-1),-1)
  else if b≤11 then (b-4,0)
  else if b≤14 then (b-11,1) else (1,2)

theorem unpack {k m} (h : good k m) :
    decode (pack k m)=(m,if m=0 then 0 else k) := by
  rcases h with e|⟨rfl,rfl⟩|⟨rfl,e⟩|⟨rfl,l,b⟩|⟨rfl,l,b⟩|⟨rfl,rfl⟩
  · subst m;rfl
  · rfl
  · rcases e with rfl|rfl|rfl <;> rfl
  · have l' : m≠0 := by omega
    have p : pack 0 m=4+m := by simp [pack,l']
    rw [p,decode,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_left (by omega)]
    simp [l']
  · have l' : m≠0 := by omega
    have p : pack 1 m=11+m := by simp [pack,l']
    rw [p,decode,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    simp [l']
  rfl

theorem unpacked (w : Strip) : decode (key w)=(dom w,if dom w=0 then 0 else shift w) :=
  unpack (shapes w)

theorem faithful {u v : Strip} (h : key u=key v) : same u v := by
  have p := congrArg decode h
  rw [unpacked,unpacked,Prod.mk.injEq] at p
  apply masked p.1
  intro b
  simpa [←p.1,b] using p.2

theorem dom_same {u v : Strip} (h : same u v) : dom u=dom v := by
  simp [dom,alive,h 0 (by decide),h 1 (by decide),h 2 (by decide)]

theorem at_shift {u v : Strip} {i} (h : same u v) (a : i≤2) (b : alive u i≠0) :
    shift u=shift v := by
  cases e : flow u i with
  | none => simp [alive,e] at b
  | some j =>
    have x := displacement e
    have y := displacement ((h i a).symm.trans e)
    omega

theorem same_key {u v : Strip} (h : same u v) : key u=key v := by
  rw [key,key,← dom_same h]
  by_cases p : dom u=0
  · simp [p,pack]
  have g : alive u 0≠0 ∨ alive u 1≠0 ∨ alive u 2≠0 := by unfold dom at p;omega
  rcases g with t|t|t <;> rw [at_shift h (by decide) t]

theorem concatenated {u v x y : Strip} (a : key u=key v) (b : key x=key y) :
    key (u++x)=key (v++y) := by
  have r : key (u++x)=key (v++x) := by
    simpa using same_key (congruent (faithful a) [] x)
  exact r.trans (by simpa using same_key (congruent (faithful b) v []))

end Xinghan.Marked.Cut
