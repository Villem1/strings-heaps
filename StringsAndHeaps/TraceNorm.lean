import StringsAndHeaps.Order
import StringsAndHeaps.Conflict


def insertStep (o : STO A) (s : List A) (a : A) : List A :=
  match s with
  | [] => [a]
  | x::xs => if (o.rel a x) then
              a::x::xs
            else
              x::(insertStep o xs a)

def insertNf (c : Conflict A) (o : STO A) (nf : List (List A)) (a : A) : List (List A) :=
  match nf with
  | [] => [[a]]
  | s1 :: nf' =>
      if isConflict c a s1 then
        [a] :: s1 :: nf'
      else
        if atHead nf' (fun s2 => isConflict c a s2) then
          insertStep o s1 a :: nf'
        else
          s1 :: insertNf c o nf' a

def norm' (c : Conflict A) (o : STO A) (nf : List (List A)) (u : List A) : List (List A) :=
  match u with
  | [] => nf
  | x::xs => norm' c o (insertNf c o nf x) xs



def norm (c : Conflict A) (o : STO A) (u : List A) : List (List A) :=
  norm' c o [] u


def emb (nf : List (List A)) : List A :=
  nf.flatten.reverse
