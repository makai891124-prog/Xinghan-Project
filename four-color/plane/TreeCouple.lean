import TreeCounts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

abbrev Bundle := Sigma (fun _ : List Digit => List Digit)

def entryAt (i : ℕ) (x : List Digit) := (x.drop i).headD 0

def splice (i : ℕ) (x y : List Digit) := x.take i ++ y ++ x.drop (i+1)

lemma cut_parts (g : x.length = i) (a : Digit) (y : List Digit) :
    entryAt i (x ++ [a] ++ y) = a ∧ (x ++ [a] ++ y).take i = x ∧
      (x ++ [a] ++ y).drop (i+1) = y := by
  subst i
  rw [List.append_assoc,entryAt,List.drop_left,List.take_left,← List.drop_drop,List.drop_left]
  exact ⟨rfl,rfl,rfl⟩

lemma ext_parts (k : Run (fit P leaf) x a) :
    (x.take (earlier P)).length = earlier P ∧
    x = splice (earlier P) x [entryAt (earlier P) x] := by
  obtain ⟨p,w,q,d,h,rfl,s,_⟩ := unplug P k
  cases s
  obtain ⟨i,j,t⟩ := cut_parts h d q
  rw [splice,i,j,t]
  exact ⟨h,rfl⟩

theorem couple (g : earlier P = earlier Q) (v : x ∈ commonRows (fit P leaf) (fit Q leaf))
    (w : y ∈ atRoot A B (entryAt (earlier P) x)) :
    splice (earlier P) x y ∈ commonRows (fit P A) (fit Q B) := by
  obtain ⟨d,u⟩ := common_witness.mp v
  obtain ⟨i,j⟩ := both_runs.mp u
  obtain ⟨h,e⟩ := ext_parts i
  obtain ⟨f,r⟩ := both_runs.mp w
  have p : Run (fit P leaf) (splice (earlier P) x [entryAt (earlier P) x]) d := e ▸ i
  have q : Run (fit Q leaf) (splice (earlier P) x [entryAt (earlier P) x]) d := e ▸ j
  exact common_witness.mpr ⟨d,both_runs.mpr ⟨fill_run h p f,fill_run (h.trans g) q r⟩⟩

theorem uncouple (g : earlier P = earlier Q) (a : deg A = deg B)
    (whole : x ∈ commonRows (fit P A) (fit Q B)) :
    ∃ p ∈ commonRows (fit P leaf) (fit Q leaf),
      ∃ v ∈ atRoot A B (entryAt (earlier P) p), splice (earlier P) p v = x := by
  obtain ⟨d,f⟩ := common_witness.mp whole
  obtain ⟨u,v⟩ := both_runs.mp f
  obtain ⟨p,w,q,b,h,rfl,s,i⟩ := unplug P u
  obtain ⟨p',w',q',e,k,y,t,j⟩ := unplug Q v
  obtain ⟨rfl,rfl,rfl⟩ := compare_parts y ((h.trans g).trans k.symm)
    (by rw [card_run s,card_run t,a])
  obtain rfl := run_unique s t
  obtain ⟨r,v,u⟩ := cut_parts h b q
  refine ⟨_,common_witness.mpr ⟨_,both_runs.mpr ⟨i _ _ (.tip b),j _ _ (.tip b)⟩⟩,w,?_,?_⟩
  · rw [r]
    exact both_runs.mpr ⟨s,t⟩
  rw [splice,v,u]

end Canopy

end Xinghan.Plane
