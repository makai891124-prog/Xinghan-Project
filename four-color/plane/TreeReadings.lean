import TreeCompare

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

def weld (V W : Finset (List Digit)) :=
  (V ×ˢ W).image fun a => a.1 ++ a.2

lemma in_weld : x ∈ weld V W ↔ ∃ s ∈ V, ∃ t ∈ W, s ++ t = x := by
  constructor
  · intro f
    obtain ⟨⟨s,t⟩,i,rfl⟩ := Finset.mem_image.mp f
    exact ⟨s,(Finset.mem_product.mp i).1,t,(Finset.mem_product.mp i).2,rfl⟩
  rintro ⟨s,u,t,v,rfl⟩
  exact Finset.mem_image.mpr ⟨(s,t),Finset.mem_product.mpr ⟨u,v⟩,rfl⟩

lemma weld_size (m : ℕ) (h : ∀ x ∈ V, x.length = m) (W : Finset (List Digit)) :
    (weld V W).card = V.card * W.card := by
  rw [weld,←Finset.card_product,Finset.card_image_iff]
  intro p a q b t
  have u := h _ (Finset.mem_product.mp a).1
  have v := h _ (Finset.mem_product.mp b).1
  obtain ⟨i,j⟩ := List.append_inj t (u.trans v.symm)
  exact Prod.ext i j

def reports : Shape → Digit → Finset (List Digit)
  | leaf, a => {[a]}
  | fork l r,a =>
    weld (reports l (a+1)) (reports r (a-1)) ∪
    weld (reports l (a+2)) (reports r (a-2))

lemma apply_gate {d : Digit} (g : d ≠ 0)
    (h : Run l x (a+d)) (k : Run r y (a-d)) : Run (fork l r) (x++y) a := by
  obtain ⟨n,v⟩ := run_rule a d g
  have m := Run.join h k n
  rw [v] at m
  exact m

lemma reports_run (h : x ∈ reports T a) : Run T x a := by
  induction T generalizing x a with
  | leaf =>
    rw [reports,Finset.mem_singleton] at h
    exact h.symm ▸ Run.tip _
  | fork l r il ir =>
    rw [reports,Finset.mem_union,in_weld,in_weld] at h
    rcases h with ⟨_,g,_,b,rfl⟩|⟨_,g,_,b,rfl⟩
    · exact apply_gate (d:=1) (by decide) (il g) (ir b)
    exact apply_gate (d:=2) (by decide) (il g) (ir b)

lemma run_unique (h : Run T x a) (k : Run U x b) : a = b := by
  obtain ⟨p,f,u⟩ := run_iff.mp h
  obtain ⟨q,g,v⟩ := run_iff.mp k
  exact (sign_sum f g u v).1

lemma reports_len (h : x ∈ reports T a) : x.length = deg T + 1 := card_run (reports_run h)

end Canopy

end Xinghan.Plane
