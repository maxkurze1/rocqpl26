FILES := $(wildcard *.v)

build: Makefile.coq
	$(MAKE) -f Makefile.coq

clean::
	if [ -e Makefile.coq ]; then $(MAKE) -f Makefile.coq cleanall; fi
	rm -f Makefile.coq Makefile.coq.conf

Makefile.coq:
	coq_makefile -Q . Tutorial -o Makefile.coq $(FILES)

-include Makefile.coq

.PHONY: build clean