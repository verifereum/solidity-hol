signature solidityLinkLib =
sig
  include Abbrev

  type key = string * string
  type site = {offset : int, key : key}
  type image
  exception LinkError of string

  val library_declarations : JSON.value -> (key * IntInf.int) list
  val qualified_name : key -> string
  val key_term : key -> term
  val read_image : key list -> JSON.value -> image
  val read_plain_image : JSON.value -> image
  val bytes : image -> int list
  val sites : image -> site list
  val sites_term : image -> term
end
